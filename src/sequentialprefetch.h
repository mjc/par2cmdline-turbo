//  This file is part of par2cmdline (a PAR 2.0 compatible file verification and
//  repair tool). See http://parchive.sourceforge.net for details of PAR 2.0.
//
//  Copyright (c) 2026 Michael Nightingale
//
//  par2cmdline is free software; you can redistribute it and/or modify
//  it under the terms of the GNU General Public License as published by
//  the Free Software Foundation; either version 2 of the License, or
//  (at your option) any later version.
//
//  par2cmdline is distributed in the hope that it will be useful,
//  but WITHOUT ANY WARRANTY; without even the implied warranty of
//  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
//  GNU General Public License for more details.
//
//  You should have received a copy of the GNU General Public License
//  along with this program; if not, write to the Free Software
//  Foundation, Inc., 59 Temple Place, Suite 330, Boston, MA  02111-1307  USA

#ifndef __SEQUENTIALPREFETCH_H__
#define __SEQUENTIALPREFETCH_H__

#include <cassert>
#include <condition_variable>
#include <cstddef>
#include <mutex>
#include <thread>

#include "datablock.h"
#include "diskfile.h"

namespace par2
{

// Overlaps sequential DataBlock reads across a fixed ring of transfer buffers
// with downstream copy and Reed-Solomon processing.
//
// The caller owns the ring buffers and retires each consumed slot (via
// mark_retired) only after all downstream readers/processors of that slot have
// finished. Calling stop_and_join (also invoked by the destructor) guarantees
// the reader thread has exited and closed any file it opened before returning.
class SequentialBlockPrefetch
{
public:
  struct NeverStop
  {
    bool operator()(void) const {return false;}
  };

  struct IgnoreOpenFailure
  {
    void operator()(DiskFile *) const {}
  };

  SequentialBlockPrefetch(void)
    : loaded(0)
    , retired(0)
    , read_ok(true)
    , stop(false)
    , cancelled(false)
  {
  }

  SequentialBlockPrefetch(const SequentialBlockPrefetch &) = delete;
  SequentialBlockPrefetch& operator=(const SequentialBlockPrefetch &) = delete;

  ~SequentialBlockPrefetch(void)
  {
    stop_and_join();
  }

  template <typename BlockAccessor,
            typename ShouldStop = NeverStop,
            typename OnOpenFailed = IgnoreOpenFailure>
  void start(u32 blockcount,
             u32 ring_size,
             u64 blockoffset,
             size_t blocklength,
             void *transferbuffer,
             size_t chunksize,
             BlockAccessor get_block,
             ShouldStop should_stop = ShouldStop(),
             OnOpenFailed on_open_failed = OnOpenFailed())
  {
    stop_and_join();

    if (blockcount == 0 || ring_size == 0)
      return;

    assert(transferbuffer != 0);

    {
      std::lock_guard<std::mutex> lock(mtx);
      loaded = 0;
      retired = 0;
      read_ok = true;
      stop = false;
      cancelled = false;
    }

    reader = std::thread([this,
                          blockcount,
                          ring_size,
                          blockoffset,
                          blocklength,
                          transferbuffer,
                          chunksize,
                          get_block,
                          should_stop,
                          on_open_failed]() mutable
    {
      DiskFile *lastopenfile = 0;
      bool openedbyus = false;

      auto close_last = [&]()
      {
        if (lastopenfile != 0 && openedbyus)
          lastopenfile->Close();
        lastopenfile = 0;
        openedbyus = false;
      };

      for (u32 rb = 0; rb < blockcount; ++rb)
      {
        {
          std::unique_lock<std::mutex> lock(mtx);
          cv.wait(lock, [&]() {return stop || (rb - retired < ring_size);});
          if (stop)
            break;
        }

        if (should_stop())
        {
          close_last();
          {
            std::lock_guard<std::mutex> lock(mtx);
            cancelled = true;
            stop = true;
          }
          cv.notify_all();
          return;
        }

        DataBlock *block = get_block(rb);
        DiskFile *file = block != 0 ? block->GetDiskFile() : 0;
        if (file == 0)
        {
          close_last();
          {
            std::lock_guard<std::mutex> lock(mtx);
            read_ok = false;
          }
          cv.notify_all();
          return;
        }

        if (lastopenfile != file)
        {
          close_last();

          lastopenfile = file;
          openedbyus = !lastopenfile->IsOpen();
          if (openedbyus && !lastopenfile->Open())
          {
            on_open_failed(lastopenfile);
            lastopenfile = 0;
            openedbyus = false;
            {
              std::lock_guard<std::mutex> lock(mtx);
              read_ok = false;
            }
            cv.notify_all();
            return;
          }
        }

        const u32 slot = rb % ring_size;
        void *dst = static_cast<u8*>(transferbuffer) + chunksize * slot;
        if (!block->ReadData(blockoffset, blocklength, dst))
        {
          close_last();
          {
            std::lock_guard<std::mutex> lock(mtx);
            read_ok = false;
          }
          cv.notify_all();
          return;
        }

        {
          std::lock_guard<std::mutex> lock(mtx);
          loaded = rb + 1;
        }
        cv.notify_all();
      }

      close_last();
    });
  }

  // Wait until block index idx has been loaded into its ring slot.
  // Returns false if reading failed, was stopped, or was cancelled before idx
  // became available.
  bool wait_ready(u32 idx)
  {
    std::unique_lock<std::mutex> lock(mtx);
    cv.wait(lock, [&]() {return !read_ok || stop || cancelled || loaded > idx;});
    return !stop && !cancelled && loaded > idx;
  }

  // Allow the reader thread to reuse ring slots up to (count - 1).
  void mark_retired(u32 count)
  {
    {
      std::lock_guard<std::mutex> lock(mtx);
      if (count > retired)
        retired = count;
    }
    cv.notify_one();
  }

  // Signal the reader thread to stop and join it. Safe to call repeatedly.
  void stop_and_join(void)
  {
    {
      std::lock_guard<std::mutex> lock(mtx);
      stop = true;
    }
    cv.notify_all();
    if (reader.joinable())
      reader.join();
  }

  bool was_cancelled(void) const
  {
    std::lock_guard<std::mutex> lock(mtx);
    return cancelled;
  }

  bool failed(void) const
  {
    std::lock_guard<std::mutex> lock(mtx);
    return !read_ok;
  }

private:
  mutable std::mutex      mtx;
  std::condition_variable cv;
  u32                     loaded;
  u32                     retired;
  bool                    read_ok;
  bool                    stop;
  bool                    cancelled;
  std::thread             reader;
};

} // namespace par2

#endif // __SEQUENTIALPREFETCH_H__
