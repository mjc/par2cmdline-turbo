//  This file is part of par2cmdline (a PAR 2.0 compatible file verification and
//  repair tool). See http://parchive.sourceforge.net for details of PAR 2.0.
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

//  Bridge between the isolated par2cmdline 0.1 GF16 code, gf16_v01_test, and
//  gf16_v01_reference_test.

#ifndef __V01_BRIDGE_H__
#define __V01_BRIDGE_H__

#include <cstddef>
#include <cstdint>
#include <vector>

namespace par2_v01
{

// Multiply a buffer of 16-bit little-endian words (length must be a multiple
// of 4 bytes) by factor and XOR into output, using par2cmdline 0.1.
void multiply_add(uint16_t factor, size_t size, const void *input, void *output);

// Build a create (repair == false) or repair (repair == true) matrix using
// par2cmdline 0.1. On success, fills matrix with rows * in_present.size()
// factors in row-major order and returns true.
bool compute_matrix(const std::vector<bool> &in_present,
                    const std::vector<uint16_t> &exponents,
                    bool repair,
                    std::vector<uint16_t> &matrix,
                    unsigned int rows);

} // namespace par2_v01

#endif // __V01_BRIDGE_H__
