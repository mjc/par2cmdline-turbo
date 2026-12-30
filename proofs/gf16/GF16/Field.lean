/-
  2. What does the number 0x0001100B in the spec do?

  PAR 2.0, “Recovery Slice packet”, first paragraph
  https://parchive.github.io/doc/Parity%20Volume%20Set%20Specification%20v2.0.html#i__134603784_890

  A field is a set of values where we can add, subtract, multiply and
  divide by any nonzero value. PAR2 has 65,536 possible two-byte words.
  Poly.lean gave us XOR for addition and subtraction. Here we check two
  things about multiplication.

    How do we keep the result in 16 bits? Compare gfMul, which does long
    division at the end, with shiftXorMul, which reduces after each shift.

    Can we undo multiplication by any nonzero word? That depends on the
    particular divisor. We prove irreducible_poly and use it in exists_inv.
    This is why the choice of bits in the spec matters for repair.

  The spec gives the field. The proofs below explain why it works.
  On a first pass, follow poly, gfMul, shiftStep and shiftXorMul, then
  skip to GF16 near the end to see what a caller can rely on.
-/
import GF16.Poly

namespace GF16Proof

-- Leading zeros change nothing. Bit 16 (the 17th bit from the right) marks
-- where reduction starts. Bits 12, 3, 1 and 0 tell us which lower bits to
-- toggle. (The PAR 2.0 spec calls 0x0001100B the "generator"; here we call
-- it the divisor or defining polynomial to keep it separate from 2, which
-- is a multiplicative generator of order 65535.)
/-- The PAR2 defining polynomial `x^16 + x^12 + x^3 + x + 1`. -/
def poly : Nat := 0x1100B

theorem poly_ne_zero : poly ≠ 0 := by decide
theorem poly_log2 : poly.log2 = 16 := by decide
theorem pow2_poly_log2 : 2 ^ poly.log2 = 0x10000 := by
  rw [poly_log2]

-- Check the first 17 positions by computation (decide). All positions
-- above them are zero because the leading bit is at position 16.
/-- `poly` has set bits exactly at exponents 0, 1, 3, 12, and 16. -/
theorem poly_coeff (k : Nat) :
    poly.testBit k = (k == 0 || k == 1 || k == 3 || k == 12 || k == 16) := by
  by_cases h : k < 17
  · revert k; decide
  · have hgt : poly.log2 < k := by rw [poly_log2]; omega
    rw [testBit_gt_log2 hgt]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h3 : k ≠ 3 := by omega
    have h12 : k ≠ 12 := by omega
    have h16 : k ≠ 16 := by omega
    simp [h0, h1, h3, h12, h16]

-- Later we ask Lean to check two specific products in rabin8_coprime.
-- This version runs for a fixed number of bits. The proof below shows
-- it gives the same result as pMul whenever the count covers a.
/-- Structurally-recursive `pMul` helper for fast kernel evaluation when `a < 2 ^ fuel`. -/
def pMulFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, a, b, acc =>
    pMulFuel n (a >>> 1) (b <<< 1) (if a.testBit 0 then acc ^^^ b else acc)

theorem pMulFuel_eq (fuel a b acc : Nat) (ha : a < 2 ^ fuel) :
    pMulFuel fuel a b acc = acc ^^^ pMul a b := by
  induction fuel generalizing a b acc with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp [pMulFuel]
  | succ n ih =>
    unfold pMulFuel
    have ha' : a >>> 1 < 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ] at *
      omega
    rw [ih (a >>> 1) (b <<< 1) _ ha']
    by_cases haz : a = 0
    · subst haz; simp
    · rw [pMul_step haz]
      cases a.testBit 0 <;> simp [Nat.xor_assoc]

-- First form the full product. Then divide by poly and keep the
-- remainder. This is the rule every other multiplier must agree with.
/-- Multiplication in `GF(2)[x] / (poly)`. -/
def gfMul (a b : Nat) : Nat := pRem (pMul a b) poly

-- An exponent counts repeated multiplications. For example, an
-- exponent of 3 means multiplying 1 by the same word three times.
-- The recovery slice's exponent says how many times to multiply by
-- a slice's constant. Start at one and reduce each product. Here m can
-- be any nonzero divisor, so we can reuse the rules for possible factors
-- of poly. The suffixes add and mul refer to operations on exponents.
/-- Specification of `a^n mod m` by repeated multiplication. -/
def pPowSpec (m a : Nat) : Nat → Nat
  | 0 => pRem 1 m
  | n + 1 => pRem (pMul (pPowSpec m a n) a) m

theorem pRem_idem (x m : Nat) (hm : m ≠ 0) : pRem (pRem x m) m = pRem x m :=
  pRem_eq_self hm (pRem_lt_pow2 x m hm)

theorem pRem_pMul_both (a b m : Nat) (hm : m ≠ 0) :
    pRem (pMul (pRem a m) (pRem b m)) m = pRem (pMul a b) m := by
  rw [pRem_pMul_left _ _ _ hm, pRem_pMul_right _ _ _ hm]

theorem pPowSpec_rem (m a n : Nat) (hm : m ≠ 0) :
    pRem (pPowSpec m a n) m = pPowSpec m a n := by
  cases n with
  | zero => exact pRem_idem 1 m hm
  | succ n => exact pRem_idem _ m hm

theorem pPowSpec_add (m a i j : Nat) (hm : m ≠ 0) :
    pPowSpec m a (i + j) = pRem (pMul (pPowSpec m a i) (pPowSpec m a j)) m := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, pPowSpec]
    rw [pRem_pMul_right _ _ _ hm, pMul_one_right, pPowSpec_rem m a i hm]
  | succ j ih =>
    rw [Nat.add_succ, pPowSpec, ih, pPowSpec]
    rw [pRem_pMul_left _ _ _ hm, pRem_pMul_right _ _ _ hm, pMul_assoc]

theorem pPowSpec_mul (m a i j : Nat) (hm : m ≠ 0) :
    pPowSpec m a (i * j) = pPowSpec m (pPowSpec m a i) j := by
  induction j with
  | zero => simp [pPowSpec]
  | succ j ih =>
    rw [Nat.mul_succ, pPowSpec_add m a (i * j) i hm, ih, pPowSpec]

-- Squaring (a + b) gives a² + ab + ba + b². In characteristic 2 (meaning
-- 1 + 1 = 0, so a term added to itself cancels under XOR), the middle two
-- terms vanish. This makes squaring especially useful for checking the divisor.
/-- `a ↦ a^2 mod m` is additive in characteristic 2. -/
theorem pPow2_xor_mod (a b m : Nat) (hm : m ≠ 0) :
    pRem (pMul (a ^^^ b) (a ^^^ b)) m =
      pRem (pMul a a) m ^^^ pRem (pMul b b) m := by
  rw [pMul_xor_left, pMul_xor_right, pMul_xor_right]
  have hmid : pMul a b ^^^ pMul b a = 0 := by rw [pMul_comm b a, Nat.xor_self]
  have hsimp : (pMul a a ^^^ pMul a b) ^^^ (pMul b a ^^^ pMul b b) = pMul a a ^^^ pMul b b := by
    rw [Nat.xor_assoc, ← Nat.xor_assoc (pMul a b) (pMul b a), hmid, Nat.zero_xor]
  rw [hsimp, pRem_xor _ _ _ hm]

-- Each squaring doubles the exponent. Starting at x we get x², x⁴,
-- x⁸ and so on. frobPow counts squarings (the Frobenius map in
-- characteristic 2). The next proofs show we can split the count into
-- stages and square sums and products in parts.
/-- Repeated squaring `k` times modulo `m`: computes `a^(2^k) mod m`. -/
def frobPow (m a : Nat) : Nat → Nat
  | 0 => pRem a m
  | k + 1 =>
    let prev := frobPow m a k
    pRem (pMul prev prev) m

theorem frobPow_rem (m a k : Nat) (hm : m ≠ 0) :
    pRem (frobPow m a k) m = frobPow m a k := by
  cases k with
  | zero => exact pRem_idem a m hm
  | succ k => exact pRem_idem _ m hm

theorem frobPow_mod (m a k : Nat) (hm : m ≠ 0) :
    frobPow m (pRem a m) k = frobPow m a k := by
  induction k with
  | zero => exact pRem_idem a m hm
  | succ k ih =>
    change pRem (pMul (frobPow m (pRem a m) k) (frobPow m (pRem a m) k)) m =
           pRem (pMul (frobPow m a k) (frobPow m a k)) m
    rw [ih]

theorem frobPow_add (m a i j : Nat) (hm : m ≠ 0) :
    frobPow m a (i + j) = frobPow m (frobPow m a i) j := by
  induction j with
  | zero => exact (frobPow_rem m a i hm).symm
  | succ j ih =>
    rw [Nat.add_succ, frobPow, frobPow, ih]

theorem frobPow_xor (m a b k : Nat) (hm : m ≠ 0) :
    frobPow m (a ^^^ b) k = frobPow m a k ^^^ frobPow m b k := by
  induction k with
  | zero => exact pRem_xor a b m hm
  | succ k ih =>
    change pRem (pMul (frobPow m (a ^^^ b) k) (frobPow m (a ^^^ b) k)) m = _
    rw [ih, pPow2_xor_mod _ _ m hm]; rfl

theorem frobPow_mul (m a b k : Nat) (hm : m ≠ 0) :
    frobPow m (pMul a b) k = pRem (pMul (frobPow m a k) (frobPow m b k)) m := by
  induction k with
  | zero => exact (pRem_pMul_both a b m hm).symm
  | succ k ih =>
    change pRem (pMul (frobPow m (pMul a b) k) (frobPow m (pMul a b) k)) m = _
    rw [ih, pRem_pMul_both _ _ _ hm]
    change _ = pRem (pMul (pRem (pMul (frobPow m a k) (frobPow m a k)) m)
                          (pRem (pMul (frobPow m b k) (frobPow m b k)) m)) m
    rw [pRem_pMul_both _ _ _ hm]
    congr 1
    rw [pMul_assoc, ← pMul_assoc (frobPow m b k), pMul_comm (frobPow m b k) (frobPow m a k),
        pMul_assoc, ← pMul_assoc]

theorem frobPow_one (m k : Nat) (hm : m ≠ 0) : frobPow m 1 k = pRem 1 m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pRem (pMul (frobPow m 1 k) (frobPow m 1 k)) m = pRem 1 m
    rw [ih, pRem_pMul_both _ _ _ hm, pMul_one_left]

theorem frobPow_zero (m k : Nat) (hm : m ≠ 0) : frobPow m 0 k = 0 := by
  induction k with
  | zero => exact (pDvd_iff_pRem_eq_zero hm).mp (pDvd_zero m)
  | succ k ih =>
    change pRem (pMul (frobPow m 0 k) (frobPow m 0 k)) m = 0
    rw [ih, pMul_zero_left]
    exact (pDvd_iff_pRem_eq_zero hm).mp (pDvd_zero m)

-- Check that k squarings give the same answer as 2^k multiplications
-- starting from one. This connects the shortcut to the simple rule.
theorem frobPow_eq_pPowSpec (m a k : Nat) (hm : m ≠ 0) :
    frobPow m a k = pPowSpec m a (2 ^ k) := by
  induction k with
  | zero =>
    simp only [frobPow, Nat.pow_zero, pPowSpec]
    rw [pRem_pMul_left _ _ _ hm, pMul_one_left]
  | succ k ih =>
    change pRem (pMul (frobPow m a k) (frobPow m a k)) m = pPowSpec m a (2 ^ (k + 1))
    rw [ih, Nat.pow_succ, Nat.mul_two, pPowSpec_add m a _ _ hm]

-- Suppose x comes back to itself after k squarings. Every bit pattern
-- is a sum of powers of x. Squaring respects both sums and products,
-- so the entire pattern comes back too. Lean writes x as the bit mask 2.
/-- If `x^(2^k) ≡ x (mod m)`, then `a^(2^k) ≡ a (mod m)` for every polynomial `a`. -/
theorem frobPow_fix_all {m k : Nat} (hm : m ≠ 0) (hx : frobPow m 2 k = pRem 2 m) :
    ∀ a, frobPow m a k = pRem a m := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0
      rw [frobPow_zero m k hm, (pDvd_iff_pRem_eq_zero hm).mp (pDvd_zero m)]
    · have hsplit : a = (if a.testBit 0 then 1 else 0) ^^^ pMul 2 (a >>> 1) := by
        apply Nat.eq_of_testBit_eq; intro i
        have hmul2 : pMul 2 (a >>> 1) = (a >>> 1) <<< 1 := pMul_pow2_left 1 (a >>> 1)
        rw [hmul2, Nat.testBit_xor, Nat.testBit_shiftLeft]
        cases i with
        | zero =>
          cases a.testBit 0 <;> simp
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : 2 ≤ 2 ^ (i + 1) := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i + 1)
              simpa using this
            simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (i + 1))]
          cases a.testBit 0 <;> simp [h1, Nat.testBit_shiftRight, Nat.add_comm]
      have hlhs : frobPow m a k = frobPow m ((if a.testBit 0 then 1 else 0) ^^^ pMul 2 (a >>> 1)) k :=
        congrArg (fun z => frobPow m z k) hsplit
      have hrhs : pRem a m = pRem ((if a.testBit 0 then 1 else 0) ^^^ pMul 2 (a >>> 1)) m :=
        congrArg (fun z => pRem z m) hsplit
      rw [hlhs, hrhs, frobPow_xor m _ _ k hm, pRem_xor _ _ m hm]
      have hlo : frobPow m (if a.testBit 0 then 1 else 0) k = pRem (if a.testBit 0 then 1 else 0) m := by
        cases a.testBit 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [frobPow_zero m k hm, (pDvd_iff_pRem_eq_zero hm).mp (pDvd_zero m)]
        · simp only [↓reduceIte]
          exact frobPow_one m k hm
      rw [hlo, frobPow_mul m 2 (a >>> 1) k hm, hx, ih (a >>> 1) (shr1_lt ha0), pRem_pMul_both _ _ _ hm]

-- Once a block of k steps returns the input, we can repeat that block.
/-- If `x^(2^k) ≡ x (mod m)`, then `a^(2^(k*t)) ≡ a (mod m)` for all `a` and `t`. -/
theorem frobPow_fix_mul {m k : Nat} (hm : m ≠ 0) (hx : frobPow m 2 k = pRem 2 m) (a t : Nat) :
    frobPow m a (k * t) = pRem a m := by
  have hall := frobPow_fix_all hm hx
  induction t with
  | zero => simp [frobPow]
  | succ t ih =>
    rw [Nat.mul_succ, frobPow_add m a (k * t) k hm, ih, frobPow_mod m a k hm, hall a]

-- Back to PAR2. Multiplying by x shifts every bit up one place.
-- Only bit 16 can spill out. If it does, one XOR clears it and changes
-- the four low positions specified by poly. For example,
--   shiftStep 0x8000 = 0x10000 XOR 0x1100B = 0x100B.
-- This is the same 4107 that appears in the spec's example constants.
/-- Shifting left by 1 and reducing modulo 0x1100B if bit 16 is set. -/
def shiftStep (x : Nat) : Nat :=
  let s := x <<< 1
  if s >= 0x10000 then s ^^^ poly else s

-- Check both branches. With overflow the result fits and differs from
-- the shifted word by exactly poly. Use pRem_unique from Poly.lean.
-- Without overflow the shifted word is already its own remainder.
theorem shiftStep_eq_pRem {x : Nat} (hx : x < 0x10000) :
    shiftStep x = pRem (x <<< 1) poly := by
  unfold shiftStep
  dsimp only
  by_cases h : x <<< 1 ≥ 0x10000
  · rw [ite_eq_left h]
    have hlt : x <<< 1 < 0x20000 := by rw [Nat.shiftLeft_eq]; omega
    have hres_lt : (x <<< 1) ^^^ poly < 0x10000 := by
      have h1 : (x <<< 1).testBit 16 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      have h2 : poly.testBit 16 = true := by decide
      have hxor_lt : (x <<< 1) ^^^ poly < 2 ^ 17 :=
        Nat.xor_lt_two_pow (by omega : x <<< 1 < 2 ^ 17) (by decide : poly < 2 ^ 17)
      by_cases hlt16 : (x <<< 1) ^^^ poly < 0x10000
      · exact hlt16
      · have hbit16 : ((x <<< 1) ^^^ poly).testBit 16 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        rw [Nat.testBit_xor, h1, h2] at hbit16
        cases hbit16
    symm
    apply pRem_unique (pRem_lt_pow2 _ _ poly_ne_zero) (by rw [pow2_poly_log2]; exact hres_lt)
    have hd := pDvd_self_xor_pRem (x <<< 1) poly poly_ne_zero
    have hflip : pRem (x <<< 1) poly ^^^ ((x <<< 1) ^^^ poly) =
                 poly ^^^ ((x <<< 1) ^^^ pRem (x <<< 1) poly) := by
      rw [Nat.xor_comm (pRem (x <<< 1) poly), Nat.xor_assoc, Nat.xor_comm poly, ← Nat.xor_assoc,
          Nat.xor_comm]
    rw [hflip]
    exact pDvd_xor (pDvd_refl poly) hd
  · rw [ite_eq_right h]
    exact (pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; omega)).symm

-- Read b from right to left. When the current bit is one, XOR x into
-- the running answer acc. Move to the next bit and update x with the
-- single shift above. Sixteen steps cover every bit of a word.
/-- Standard shift-and-xor GF(2^16) multiplication modulo `0x1100B`. -/
def shiftXorMulGo (i : Nat) (b : Nat) (x acc : Nat) : Nat :=
  match i with
  | 0 => acc
  | n + 1 =>
    let acc' := if b.testBit 0 then acc ^^^ x else acc
    shiftXorMulGo n (b >>> 1) (shiftStep x) acc'

def shiftXorMul (a b : Nat) : Nat :=
  shiftXorMulGo 16 b a 0

-- What is still owed after any number of steps? The final answer is
-- acc XOR the reduced product of x and the remaining bits of b.
-- Proving this for any starting acc lets us reuse it after each update.
private theorem shiftXorMulGo_eq (i b x acc : Nat) (hx : x < 0x10000) (hb : b < 2 ^ i) (hacc : acc < 0x10000) :
    shiftXorMulGo i b x acc = acc ^^^ pRem (pMul x b) poly := by
  induction i generalizing b x acc with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [shiftXorMulGo, (pDvd_iff_pRem_eq_zero poly_ne_zero).mp (pDvd_zero poly)]
  | succ n ih =>
    unfold shiftXorMulGo
    have hx' : shiftStep x < 0x10000 := by
      rw [shiftStep_eq_pRem hx]
      have := pRem_lt_pow2 (x <<< 1) poly poly_ne_zero
      rwa [pow2_poly_log2] at this
    have hb' : b >>> 1 < 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ] at *
      omega
    have hacc' : (if b.testBit 0 then acc ^^^ x else acc) < 0x10000 := by
      split
      · exact Nat.xor_lt_two_pow (n := 16) hacc hx
      · exact hacc
    rw [ih (b >>> 1) (shiftStep x) _ hx' hb' hacc']
    rw [shiftStep_eq_pRem hx, pRem_pMul_left _ _ _ poly_ne_zero]
    rw [pMul_comm x b, pMul_comm (x <<< 1) (b >>> 1)]
    by_cases hbz : b = 0
    · subst hbz
      simp [(pDvd_iff_pRem_eq_zero poly_ne_zero).mp (pDvd_zero poly)]
    · rw [pMul_step hbz, pRem_xor _ _ _ poly_ne_zero]
      have hterm : pRem (if b.testBit 0 then x else 0) poly = if b.testBit 0 then x else 0 := by
        split
        · exact pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; exact hx)
        · exact (pDvd_iff_pRem_eq_zero poly_ne_zero).mp (pDvd_zero poly)
      rw [hterm]
      cases b.testBit 0 <;> simp [Nat.xor_assoc]

-- Set acc to zero and i to 16. The two input bounds (ha and hb) are
-- the whole assumption here. The equality covers every pair of words.
/-- Shift-and-xor multiply mod `0x1100B` equals multiplication in `GF(2)[x] / (0x1100B)`. -/
theorem shiftXorMul_eq_gfMul {a b : Nat} (ha : a < 0x10000) (hb : b < 0x10000) :
    shiftXorMul a b = gfMul a b := by
  unfold shiftXorMul gfMul
  rw [shiftXorMulGo_eq 16 b a 0 ha hb (by decide), Nat.zero_xor]

theorem shiftXorMul_lt {a b : Nat} (ha : a < 0x10000) (hb : b < 0x10000) :
    shiftXorMul a b < 0x10000 := by
  rw [shiftXorMul_eq_gfMul ha hb]
  have := pRem_lt_pow2 (pMul a b) poly poly_ne_zero
  rwa [pow2_poly_log2] at this

-- Use the checked multiplier to square concrete words quickly. We need
-- both proofs below because each output becomes the next 16-bit input.
/-- Fast structurally-recursive Frobenius `a^(2^k) mod 0x1100B` via `shiftXorMul`. -/
def frobFast (a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 =>
    let p := frobFast a k
    shiftXorMul p p

theorem frobFast_lt {a : Nat} (ha : a < 0x10000) (k : Nat) : frobFast a k < 0x10000 := by
  induction k with
  | zero => exact ha
  | succ k ih => exact shiftXorMul_lt ih ih

theorem frobFast_eq_frobPow {a : Nat} (ha : a < 0x10000) (k : Nat) :
    frobFast a k = frobPow poly a k := by
  induction k with
  | zero =>
    exact (pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; exact ha)).symm
  | succ k ih =>
    change shiftXorMul (frobFast a k) (frobFast a k) =
           pRem (pMul (frobPow poly a k) (frobPow poly a k)) poly
    rw [shiftXorMul_eq_gfMul (frobFast_lt ha k) (frobFast_lt ha k), ih]
    rfl

-- We now check why division works. First consider any candidate divisor
-- f. We will need the product of all nonzero words that fit below f.
-- Reordering the list leaves the product alone. Multiplying each entry
-- by a adds one factor of a per entry to the overall product.
/-- Product of all elements in a list modulo `m`. -/
def listProdMod (m : Nat) : List Nat → Nat
  | [] => pRem 1 m
  | x :: xs => pRem (pMul x (listProdMod m xs)) m

theorem listProdMod_eq_of_perm (m : Nat) (hm : m ≠ 0) {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    listProdMod m l₁ = listProdMod m l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listProdMod, ih]
  | swap x y l =>
    simp only [listProdMod]
    rw [pRem_pMul_right _ _ _ hm, pRem_pMul_right _ _ _ hm]
    rw [← pMul_assoc, ← pMul_assoc, pMul_comm y x]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listProdMod_map_mul (m a : Nat) (hm : m ≠ 0) (l : List Nat) :
    listProdMod m (l.map (fun u => pRem (pMul a u) m)) =
      pRem (pMul (pPowSpec m a l.length) (listProdMod m l)) m := by
  induction l with
  | nil =>
    simp [listProdMod, pPowSpec]
    rw [pRem_pMul_right _ _ _ hm, pMul_one_right, pRem_idem 1 m hm]
  | cons x xs ih =>
    simp only [List.map_cons, listProdMod, List.length_cons, pPowSpec]
    rw [ih, pRem_pMul_left _ _ _ hm, pRem_pMul_right _ _ _ hm]
    rw [pRem_pMul_left _ _ _ hm, pRem_pMul_right _ _ _ hm]
    congr 1
    rw [pMul_assoc a x, ← pMul_assoc x (pPowSpec m a xs.length),
        pMul_comm x (pPowSpec m a xs.length), pMul_assoc, ← pMul_assoc a]
    rw [pMul_comm a (pPowSpec m a xs.length)]

-- A polynomial is irreducible if it has positive degree and cannot
-- be split into two smaller factors of positive degree. This plays
-- the same role here that a prime number plays in ordinary division.
/-- `Irreducible p`: non-constant polynomial whose only factorizations are trivial. -/
def Irreducible (p : Nat) : Prop :=
  1 ≤ p.log2 ∧ ∀ a b, pMul a b = p → a = 1 ∨ b = 1

-- Assume f is irreducible for now. The last proof in Poly.lean gives
-- a common factor g of a and f and an equation for g.
theorem irred_exists_inv {f a : Nat} (hf : Irreducible f) (ha0 : a ≠ 0) (ha : a < 2 ^ f.log2) :
    ∃ u, pRem (pMul u a) f = 1 := by
  have hf0 : f ≠ 0 := by intro h; have := hf.1; simp [h] at this
  have hf1 : 1 < 2 ^ f.log2 := by
    have : 2 ^ 1 ≤ 2 ^ f.log2 := Nat.pow_le_pow_right (by omega) hf.1
    omega
  obtain ⟨hbez, hga, hgf⟩ := pEgcd_spec a f
  let g := (pEgcd a f).1
  let u := (pEgcd a f).2.1
  let v := (pEgcd a f).2.2
  obtain ⟨q, hq⟩ := hgf
  -- The only choices are 1 and f. The nonzero word a has lower degree
  -- than f, so f cannot divide it. That leaves 1.
  have hg1 : g = 1 := by
    cases hf.2 g q hq.symm with
    | inl h => exact h
    | inr hq1 =>
      rw [hq1, pMul_one_right] at hq
      have hga' : pDvd f a := by
        have hgf_eq : g = f := hq.symm
        exact hgf_eq ▸ hga
      have hle := log2_le_of_pDvd ha0 hga'
      have hlt : a.log2 < f.log2 := (Nat.log2_lt ha0).mpr ha
      omega
  -- In the equation u times a XOR v times f = 1, reducing by f removes
  -- the v term. This leaves the inverse u that we were looking for.
  refine ⟨u, ?_⟩
  have hdvd : pDvd f (pMul u a ^^^ 1) := by
    have h1 : (1 : Nat) = pMul u a ^^^ pMul v f := by
      have : pMul u a ^^^ pMul v f = g := hbez
      rw [hg1] at this; exact this.symm
    rw [h1, xor_cancel_left]
    exact ⟨v, pMul_comm v f⟩
  have := pRem_eq_of_pDvd_xor hf0 hdvd
  rwa [pRem_eq_self hf0 hf1] at this

-- Multiplying by an inverse would undo a nonzero factor. So a product
-- of nonzero words cannot be zero, and we can cancel a shared nonzero
-- factor from both sides of an equality.
theorem irred_mul_ne_zero {f a b : Nat} (hf : Irreducible f)
    (ha0 : a ≠ 0) (ha : a < 2 ^ f.log2) (hb0 : b ≠ 0) (hb : b < 2 ^ f.log2) :
    pRem (pMul a b) f ≠ 0 := by
  intro hz
  obtain ⟨u, hu⟩ := irred_exists_inv hf ha0 ha
  have hf0 : f ≠ 0 := by intro h; have := hf.1; simp [h] at this
  have h1 : pRem (pMul (pRem (pMul u a) f) b) f = pRem (pMul u (pRem (pMul a b) f)) f := by
    rw [pRem_pMul_left _ _ _ hf0, pRem_pMul_right _ _ _ hf0, pMul_assoc]
  rw [hu, pMul_one_left, pRem_eq_self hf0 hb, hz, pMul_zero_right] at h1
  rw [(pDvd_iff_pRem_eq_zero hf0).mp (pDvd_zero f)] at h1
  exact hb0 h1

theorem listProdMod_lt {f : Nat} (hf0 : f ≠ 0) (l : List Nat) :
    listProdMod f l < 2 ^ f.log2 := by
  cases l with
  | nil => exact pRem_lt_pow2 1 f hf0
  | cons x xs => exact pRem_lt_pow2 _ f hf0

theorem listProdMod_ne_zero {f : Nat} (hf : Irreducible f) (l : List Nat)
    (hmem : ∀ x ∈ l, x ≠ 0 ∧ x < 2 ^ f.log2) :
    listProdMod f l ≠ 0 := by
  have hf0 : f ≠ 0 := by intro h; have := hf.1; simp [h] at this
  have hf1 : 1 < 2 ^ f.log2 := by
    have : 2 ^ 1 ≤ 2 ^ f.log2 := Nat.pow_le_pow_right (by omega) hf.1
    omega
  induction l with
  | nil => simp [listProdMod, pRem_eq_self hf0 hf1]
  | cons x xs ih =>
    have ⟨hx0, hxlt⟩ := hmem x (by simp)
    have hxs := ih (fun y hy => hmem y (by simp [hy]))
    exact irred_mul_ne_zero hf hx0 hxlt hxs (listProdMod_lt hf0 xs)

theorem irred_cancel_right {f a c : Nat} (hf : Irreducible f)
    (hc0 : c ≠ 0) (hc : c < 2 ^ f.log2)
    (heq : pRem (pMul a c) f = pRem c f) : pRem a f = 1 := by
  have hf0 : f ≠ 0 := by intro h; have := hf.1; simp [h] at this
  obtain ⟨u, hu⟩ := irred_exists_inv hf hc0 hc
  have h1 : pRem (pMul (pRem (pMul a c) f) u) f = pRem (pMul (pRem c f) u) f := by rw [heq]
  rw [pRem_pMul_left _ _ _ hf0, pRem_pMul_left _ _ _ hf0, pMul_assoc,
      pMul_comm c u, ← pRem_pMul_right _ _ _ hf0, hu, pMul_one_right] at h1
  exact h1

-- A list drawn from another list, with no repeats and the same length,
-- contains exactly the same entries. We use this to compare products.
private theorem list_perm_of_nodup_sub_len {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hsub : l₁ ⊆ l₂) (hlen : l₁.length = l₂.length) :
    l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    have hx_mem : x ∈ l₂ := hsub (by simp)
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd₁).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd₁).2
    have hsub_xs : xs ⊆ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub (by simp [hy]))
    have hlen_xs : xs.length = (l₂.erase x).length := by
      rw [List.length_erase_of_mem hx_mem]
      simp at hlen; omega
    have hperm_xs : xs.Perm (l₂.erase x) := ih hnd_xs hsub_xs hlen_xs
    exact (List.Perm.cons x hperm_xs).trans (List.perm_cons_erase hx_mem).symm

-- Why look at repeated squaring? For an irreducible factor of degree d
-- (at least 2), x must return to itself after d squarings. Here is why.
/-- Fermat's Little Theorem in `GF(2)[x] / (f)` for irreducible `f` of degree `d ≥ 2`:
    `x^(2^d) ≡ x (mod f)`. -/
theorem frob_self_of_irred {f : Nat} (hf : Irreducible f) (hf2 : 2 ≤ f.log2) :
    frobPow f 2 f.log2 = pRem 2 f := by
  have hf0 : f ≠ 0 := by intro h; have := hf.1; simp [h] at this
  have htwo_lt : 2 < 2 ^ f.log2 := by
    have : 2 ^ 2 ≤ 2 ^ f.log2 := Nat.pow_le_pow_right (by omega) hf2
    omega
  -- List the 2^d possible remainders and leave out zero.
  let elems := (List.range (2 ^ f.log2)).filter (fun x => decide (x ≠ 0))
  have hlen : elems.length = 2 ^ f.log2 - 1 := by
    show ((List.range (2 ^ f.log2)).filter (fun x => decide (x ≠ 0))).length = 2 ^ f.log2 - 1
    cases h : 2 ^ f.log2 with
    | zero => omega
    | succ k =>
      rw [List.range_succ_eq_map, List.filter_cons]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                 List.filter_map, List.length_map]
      have hfilt : (List.range k).filter ((fun x => decide ¬x = 0) ∘ Nat.succ) = List.range k := by
        apply List.filter_eq_self.mpr
        intro y _; simp
      rw [hfilt, List.length_range]
      omega
  have hnodup : elems.Nodup := List.nodup_range.filter _
  have hmem_iff : ∀ u, u ∈ elems ↔ (u ≠ 0 ∧ u < 2 ^ f.log2) := by
    intro u
    simp only [elems, List.mem_filter, List.mem_range, decide_eq_true_eq, ne_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  -- Multiply every entry by x. We can undo that operation, so it
  -- cannot merge two entries or turn a nonzero entry into zero.
  let fmul := fun u => pRem (pMul 2 u) f
  have hmapped_mem : ∀ y ∈ elems.map fmul, y ∈ elems := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu0, hult⟩ := (hmem_iff u).mp hu
    exact (hmem_iff _).mpr ⟨irred_mul_ne_zero hf (by decide) htwo_lt hu0 hult, pRem_lt_pow2 _ _ hf0⟩
  have hmapped_inj : ∀ u ∈ elems, ∀ v ∈ elems, fmul u = fmul v → u = v := by
    intro u hu v hv heq
    obtain ⟨_, hult⟩ := (hmem_iff u).mp hu
    obtain ⟨_, hvlt⟩ := (hmem_iff v).mp hv
    obtain ⟨inv, hinv⟩ := irred_exists_inv hf (by decide) htwo_lt
    have h1 : pRem (pMul inv (fmul u)) f = pRem (pMul inv (fmul v)) f := by rw [heq]
    dsimp [fmul] at h1
    rw [pRem_pMul_right _ _ _ hf0, pRem_pMul_right _ _ _ hf0,
        ← pMul_assoc, ← pMul_assoc, ← pRem_pMul_left _ _ _ hf0,
        hinv, pMul_one_left, pRem_eq_self hf0 hult,
        ← pRem_pMul_left (pMul inv 2) v f hf0, hinv, pMul_one_left,
        pRem_eq_self hf0 hvlt] at h1
    exact h1
  have hmapped_nodup : (elems.map fmul).Nodup := by
    have hgo : ∀ (l : List Nat), l.Nodup → (∀ u ∈ l, ∀ v ∈ l, fmul u = fmul v → u = v) → (l.map fmul).Nodup := by
      intro l hnd hinj
      induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hxs (fun u hu v hv => hinj u (by simp [hu]) v (by simp [hv]))⟩
        intro hmem
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
        have : y = x := hinj y (by simp [hy]) x (by simp) hfy
        exact hx (this ▸ hy)
    exact hgo elems hnodup hmapped_inj
  -- The new list is a rearrangement. Its product equals the old
  -- product, yet it contains 2^d − 1 extra factors of x. Cancel the
  -- old product. The extra factors multiply to 1. Multiply once more
  -- by x to get x^(2^d) = x, exactly d squarings.
  have hperm : (elems.map fmul).Perm elems :=
    list_perm_of_nodup_sub_len hmapped_nodup hmapped_mem (List.length_map _)
  have hprod_eq := listProdMod_eq_of_perm f hf0 hperm
  rw [listProdMod_map_mul f 2 hf0 elems, hlen] at hprod_eq
  have hprod_ne : listProdMod f elems ≠ 0 :=
    listProdMod_ne_zero hf elems (fun x hx => (hmem_iff x).mp hx)
  have hpow1 : pPowSpec f 2 (2 ^ f.log2 - 1) = 1 := by
    have hprod_eq' : pRem (pMul (pPowSpec f 2 (2 ^ f.log2 - 1)) (listProdMod f elems)) f =
                     pRem (listProdMod f elems) f := by
      rw [hprod_eq, pRem_eq_self hf0 (listProdMod_lt hf0 elems)]
    have h := irred_cancel_right hf hprod_ne (listProdMod_lt hf0 elems) hprod_eq'
    rwa [pPowSpec_rem f 2 _ hf0] at h
  rw [frobPow_eq_pPowSpec f 2 f.log2 hf0]
  have hpos : 0 < 2 ^ f.log2 := two_pow_pos _
  rw [show 2 ^ f.log2 = (2 ^ f.log2 - 1) + 1 by omega, pPowSpec, hpow1, pMul_one_left]

-- If a polynomial splits, follow a factor of smaller positive degree.
-- The degrees cannot keep decreasing forever. This gives an irreducible
-- factor to which the squaring test applies.
/-- Every non-constant polynomial has an irreducible factor. -/
theorem exists_irred_factor (p : Nat) (hp : 1 ≤ p.log2) :
    ∃ f, Irreducible f ∧ pDvd f p := by
  induction hn : p.log2 using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hirr : Irreducible p
    · exact ⟨p, hirr, pDvd_refl p⟩
    · unfold Irreducible at hirr
      have hfac : ∃ a b, pMul a b = p ∧ a ≠ 1 ∧ b ≠ 1 := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨hp, fun a b hab => ?_⟩
        by_cases ha : a = 1
        · exact Or.inl ha
        · by_cases hb : b = 1
          · exact Or.inr hb
          · exact False.elim (hno ⟨a, b, hab, ha, hb⟩)
      obtain ⟨a, b, hab, ha1, hb1⟩ := hfac
      have hp0 : p ≠ 0 := by intro h; simp [h] at hp
      have ha0 : a ≠ 0 := by intro h; simp [h] at hab; exact hp0 hab.symm
      have hb0 : b ≠ 0 := by intro h; simp [h] at hab; exact hp0 hab.symm
      have hadeg : 1 ≤ a.log2 := by
        by_cases h : 1 ≤ a.log2
        · exact h
        · have : a < 2 ^ 1 := (Nat.log2_lt ha0).mp (by omega); omega
      have hbdeg : 1 ≤ b.log2 := by
        by_cases h : 1 ≤ b.log2
        · exact h
        · have : b < 2 ^ 1 := (Nat.log2_lt hb0).mp (by omega); omega
      have hdeg_sum : a.log2 + b.log2 = n := by
        have hmul := log2_pMul ha0 hb0
        rw [hab] at hmul
        exact hmul.symm.trans hn
      obtain ⟨f, hfi, hfa⟩ := ih a.log2 (by omega) a hadeg rfl
      exact ⟨f, hfi, pDvd_trans hfa ⟨b, hab.symm⟩⟩

-- The bit pattern for x^k before reduction is a single one at bit k.
private theorem pPowSpec_two (f k : Nat) (hf0 : f ≠ 0) :
    pPowSpec f 2 k = pRem (1 <<< k) f := by
  induction k with
  | zero => simp [pPowSpec]
  | succ k ih =>
    rw [pPowSpec, ih, pRem_pMul_left _ _ _ hf0]
    congr 1
    rw [pMul_comm, show (2 : Nat) = 1 <<< 1 from rfl, pMul_pow2_left, ← shiftLeft_succ]

-- If x returns after both a and b steps, remove the first b steps
-- from the longer run. The remaining a − b steps also return x.
/-- If `x^(2^a) ≡ x` and `x^(2^b) ≡ x (mod f)` with `b ≤ a`, then `x^(2^(a-b)) ≡ x (mod f)`. -/
private theorem frob_sub {f a b : Nat} (hf0 : f ≠ 0) (hle : b ≤ a)
    (hxa : frobPow f 2 a = pRem 2 f) (hxb : frobPow f 2 b = pRem 2 f) :
    frobPow f 2 (a - b) = pRem 2 f := by
  have h1 := frobPow_fix_all hf0 hxb (frobPow f 2 (a - b))
  rw [← frobPow_add f 2 (a - b) b hf0, show a - b + b = a by omega, hxa,
      frobPow_rem f 2 (a - b) hf0] at h1
  exact h1.symm

-- A return after r positive steps would mean f divides x^(2^r) + x.
-- If that expression has lower degree than f, it cannot be a multiple
-- of f. This lets us rule out some possible factor degrees.
/-- Helper ruling out degree `d` when `x^(2^r) ≡ x (mod f)` with `1 ≤ r` and `2^r < d`. -/
private theorem frob_small_bound {f d r : Nat} (hf0 : f ≠ 0) (hd : f.log2 = d)
    (hxr : frobPow f 2 r = pRem 2 f) (hr_lt : 2 ^ r < d) (hr_pos : 1 ≤ r) : False := by
  have hdiv : pDvd f (frobPow f 2 r ^^^ 2) := by
    rw [pDvd_iff_pRem_eq_zero hf0, pRem_xor _ _ _ hf0, frobPow_rem f 2 r hf0, hxr, Nat.xor_self]
  have hpow : frobPow f 2 r = 1 <<< (2 ^ r) := by
    rw [frobPow_eq_pPowSpec f 2 r hf0, pPowSpec_two f (2 ^ r) hf0]
    apply pRem_eq_self hf0
    rw [hd, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) hr_lt
  rw [hpow] at hdiv
  have h1_lt : 1 < 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
    omega
  have hne : (1 <<< (2 ^ r)) ^^^ 2 ≠ 0 := by
    intro hz
    have heq : 1 <<< (2 ^ r) = 2 := eq_of_xor_zero hz
    rw [Nat.shiftLeft_eq, Nat.one_mul] at heq
    have : 2 ^ 1 < 2 ^ (2 ^ r) := Nat.pow_lt_pow_right (by omega) h1_lt
    omega
  have hle : d ≤ ((1 <<< (2 ^ r)) ^^^ 2).log2 := hd ▸ log2_le_of_pDvd hne hdiv
  have hupper : ((1 <<< (2 ^ r)) ^^^ 2).log2 < 2 ^ r + 1 := by
    apply (Nat.log2_lt hne).mpr
    apply Nat.xor_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    · have : 2 ^ 2 ≤ 2 ^ (2 ^ r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  omega

-- Remove whole groups of d squarings from 16 and test what is left.
/-- Helper ruling out degrees `d` where `r + d * t = 16` and `2^r < d`. -/
private theorem frob_rem_bound {f d t r : Nat} (hf0 : f ≠ 0) (hd : f.log2 = d)
    (hxd : frobPow f 2 d = pRem 2 f) (hx16 : frobPow f 2 16 = pRem 2 f)
    (hsum : r + d * t = 16) (hr_lt : 2 ^ r < d) (hr_pos : 1 ≤ r) : False := by
  have hdt : frobPow f 2 (d * t) = pRem 2 f := frobPow_fix_mul hf0 hxd 2 t
  have hxr : frobPow f 2 r = pRem 2 f := by
    have hsub : frobPow f 2 (16 - d * t) = pRem 2 f := frob_sub hf0 (by omega) hx16 hdt
    have hreq : 16 - d * t = r := by omega
    rwa [hreq] at hsub
  exact frob_small_bound hf0 hd hxr hr_lt hr_pos

-- Rabin's irreducibility test makes two checks: 16 squarings return x,
-- and x^(2^8) + x shares no factor with poly. (The two helpers above
-- use those checks to rule out smaller factors.)
-- Now check PAR2's actual divisor. Starting with x (the word 2), each
-- sq line squares the previous result. After eight steps we get 2863.
-- XOR with the starting 2 gives 2861. After sixteen we are back at 2.
/-- Rabin's degree-8 test value: `x^(2^8) mod poly = 2863`, so `x^(2^8) + x = 2861`. -/
def rabinPow8 : Nat := 2863
def rabinPoly8 : Nat := 2861

theorem sq_0 : shiftXorMul 2 2 = 4 := by decide
theorem sq_1 : shiftXorMul 4 4 = 16 := by decide
theorem sq_2 : shiftXorMul 16 16 = 256 := by decide
theorem sq_3 : shiftXorMul 256 256 = 4107 := by decide
theorem sq_4 : shiftXorMul 4107 4107 = 7166 := by decide
theorem sq_5 : shiftXorMul 7166 7166 = 23588 := by decide
theorem sq_6 : shiftXorMul 23588 23588 = 58951 := by decide
theorem sq_7 : shiftXorMul 58951 58951 = 2863 := by decide
theorem sq_8 : shiftXorMul 2863 2863 = 5790 := by decide
theorem sq_9 : shiftXorMul 5790 5790 = 2680 := by decide
theorem sq_10 : shiftXorMul 2680 2680 = 6016 := by decide
theorem sq_11 : shiftXorMul 6016 6016 = 6951 := by decide
theorem sq_12 : shiftXorMul 6951 6951 = 3429 := by decide
theorem sq_13 : shiftXorMul 3429 3429 = 22093 := by decide
theorem sq_14 : shiftXorMul 22093 22093 = 61638 := by decide
private theorem sq_15 : shiftXorMul 61638 61638 = 2 := by decide

theorem rabin8_check : frobPow poly 2 8 = rabinPow8 := by
  rw [← frobFast_eq_frobPow (by decide : 2 < 0x10000) 8]
  simp only [frobFast, sq_0, sq_1, sq_2, sq_3, sq_4, sq_5, sq_6, sq_7, rabinPow8]

theorem rabin16_check : frobPow poly 2 16 = 2 := by
  rw [← frobFast_eq_frobPow (by decide : 2 < 0x10000) 16]
  simp only [frobFast, sq_0, sq_1, sq_2, sq_3, sq_4, sq_5, sq_6, sq_7,
             sq_8, sq_9, sq_10, sq_11, sq_12, sq_13, sq_14, sq_15]

-- Why these two multipliers? They give a short, checkable certificate.
-- A factor shared by 2861 and poly would also divide the XOR below.
-- That XOR equals 1, so no factor of positive degree can divide both.
theorem rabin8_coprime : pMul 42719 rabinPoly8 ^^^ pMul 1158 poly = 1 := by
  have h1 : pMulFuel 17 42719 rabinPoly8 0 = pMul 42719 rabinPoly8 := by
    rw [pMulFuel_eq _ _ _ _ (by decide), Nat.zero_xor]
  have h2 : pMulFuel 17 1158 poly 0 = pMul 1158 poly := by
    rw [pMulFuel_eq _ _ _ _ (by decide), Nat.zero_xor]
  rw [← h1, ← h2]
  decide

-- Suppose poly could split into two factors other than 1. We will
-- eliminate every possible degree of the smaller factor's irreducible
-- divisor. exfalso asks Lean to derive a contradiction.
/-- `poly = x^16 + x^12 + x^3 + x + 1` is irreducible over GF(2). -/
theorem irreducible_poly : Irreducible poly := by
  refine ⟨by rw [poly_log2]; omega, ?_⟩
  intro a b hab
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  by_cases hb1 : b = 1
  · exact Or.inr hb1
  exfalso
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab; exact poly_ne_zero hab.symm
  have hb0 : b ≠ 0 := by intro h; simp [h] at hab; exact poly_ne_zero hab.symm
  have hadeg : 1 ≤ a.log2 := by
    by_cases h : 1 ≤ a.log2
    · exact h
    · have : a < 2 ^ 1 := (Nat.log2_lt ha0).mp (by omega); omega
  have hbdeg : 1 ≤ b.log2 := by
    by_cases h : 1 ≤ b.log2
    · exact h
    · have : b < 2 ^ 1 := (Nat.log2_lt hb0).mp (by omega); omega
  -- The degrees add to 16, so at least one is at most 8.
  have hsum : a.log2 + b.log2 = 16 := by
    have := log2_pMul ha0 hb0; rw [hab, poly_log2] at this; exact this.symm
  have hsmall : ∃ s, 1 ≤ s.log2 ∧ s.log2 ≤ 8 ∧ pDvd s poly := by
    by_cases hle : a.log2 ≤ b.log2
    · exact ⟨a, hadeg, by omega, ⟨b, hab.symm⟩⟩
    · exact ⟨b, hbdeg, by omega, ⟨a, by rw [pMul_comm]; exact hab.symm⟩⟩
  obtain ⟨s, hs_ge, hs_le, hs_dvd⟩ := hsmall
  obtain ⟨f, hf_irr, hf_dvd_s⟩ := exists_irred_factor s hs_ge
  have hf_dvd_poly : pDvd f poly := pDvd_trans hf_dvd_s hs_dvd
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs_ge
  have hf0 : f ≠ 0 := by intro h; have := hf_irr.1; simp [h] at this
  have hf_le : f.log2 ≤ 8 := Nat.le_trans (log2_le_of_pDvd hs0 hf_dvd_s) hs_le
  have hf_ge : 1 ≤ f.log2 := hf_irr.1
  -- If f divides poly, any multiple of poly disappears when reducing
  -- by f too. That transfers the 16-step return to f.
  have hmod_f : ∀ x, pRem (pRem x poly) f = pRem x f := fun x =>
    pRem_eq_of_pDvd_xor hf0 (pDvd_trans hf_dvd_poly (by
      rw [Nat.xor_comm]; exact pDvd_self_xor_pRem x poly poly_ne_zero))
  have hfrob_mod : ∀ x k, frobPow f x k = pRem (frobPow poly x k) f := by
    intro x k
    induction k with
    | zero => exact (hmod_f x).symm
    | succ k ih =>
      change pRem (pMul (frobPow f x k) (frobPow f x k)) f = _
      rw [ih, pRem_pMul_both _ _ _ hf0, frobPow, hmod_f]
  have hx16 : frobPow f 2 16 = pRem 2 f := by
    rw [hfrob_mod 2 16, rabin16_check]
  -- An 8-step return would make f divide 2861 as well as poly.
  -- The certificate above rules that out.
  have hcontradict_rabin8 (hx8 : frobPow f 2 8 = pRem 2 f) : False := by
    have hf_dvd_r8 : pDvd f rabinPoly8 := by
      have hr : rabinPoly8 = rabinPow8 ^^^ 2 := by decide
      rw [hr, pDvd_iff_pRem_eq_zero hf0, pRem_xor _ _ _ hf0, ← rabin8_check, ← hfrob_mod 2 8, hx8, Nat.xor_self]
    have hf_dvd_1 : pDvd f 1 := by
      rw [← rabin8_coprime]
      exact pDvd_xor (pDvd_mul_left _ hf_dvd_r8) (pDvd_mul_left _ hf_dvd_poly)
    have hle0 := log2_le_of_pDvd (by decide) hf_dvd_1
    simp at hle0
    omega
  -- Degree 1 leaves only x and x + 1. Test both directly.
  -- Degrees 2, 4 and 8 would give an 8-step return.
  -- For 3, 5 and 7 the 16-step run leaves 1, 1 and 2 steps respectively.
  -- For 6, subtract 12 from 16, then 4 from 6, leaving 2 steps.
  -- In each of these last cases the small-degree bound rules out a return.
  have hd_cases : f.log2 = 1 ∨ f.log2 = 2 ∨ f.log2 = 3 ∨ f.log2 = 4 ∨
                  f.log2 = 5 ∨ f.log2 = 6 ∨ f.log2 = 7 ∨ f.log2 = 8 := by omega
  rcases hd_cases with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · have hf_val : f = 2 ∨ f = 3 := by
      have hlo : 2 ^ 1 ≤ f := h1 ▸ Nat.log2_self_le hf0
      have hhi : f < 2 ^ 2 := by have := Nat.lt_log2_self (n := f); rwa [h1] at this
      omega
    rcases hf_val with rfl | rfl
    · have := (pDvd_iff_pRem_eq_zero (by decide)).mp hf_dvd_poly
      have hnz : pRem poly 2 ≠ 0 := by decide
      exact hnz this
    · have := (pDvd_iff_pRem_eq_zero (by decide)).mp hf_dvd_poly
      have hnz : pRem poly 3 ≠ 0 := by decide
      exact hnz this
  · have hx2 : frobPow f 2 2 = pRem 2 f := h2 ▸ frob_self_of_irred hf_irr (by omega)
    exact hcontradict_rabin8 (frobPow_fix_mul hf0 hx2 2 4)
  · have hx3 : frobPow f 2 3 = pRem 2 f := h3 ▸ frob_self_of_irred hf_irr (by omega)
    exact frob_rem_bound (r := 1) (t := 5) hf0 h3 hx3 hx16 (by omega) (by decide) (by decide)
  · have hx4 : frobPow f 2 4 = pRem 2 f := h4 ▸ frob_self_of_irred hf_irr (by omega)
    exact hcontradict_rabin8 (frobPow_fix_mul hf0 hx4 2 2)
  · have hx5 : frobPow f 2 5 = pRem 2 f := h5 ▸ frob_self_of_irred hf_irr (by omega)
    exact frob_rem_bound (r := 1) (t := 3) hf0 h5 hx5 hx16 (by omega) (by decide) (by decide)
  · have hx6 : frobPow f 2 6 = pRem 2 f := h6 ▸ frob_self_of_irred hf_irr (by omega)
    have hx12 : frobPow f 2 12 = pRem 2 f := frobPow_fix_mul hf0 hx6 2 2
    have hx4 : frobPow f 2 4 = pRem 2 f := frob_sub hf0 (by decide) hx16 hx12
    have hx2 : frobPow f 2 2 = pRem 2 f := frob_sub hf0 (by decide) hx6 hx4
    exact frob_small_bound (r := 2) hf0 h6 hx2 (by decide) (by decide)
  · have hx7 : frobPow f 2 7 = pRem 2 f := h7 ▸ frob_self_of_irred hf_irr (by omega)
    exact frob_rem_bound (r := 2) (t := 2) hf0 h7 hx7 hx16 (by omega) (by decide) (by decide)
  · exact hcontradict_rabin8 (h8 ▸ frob_self_of_irred hf_irr (by omega))

-- Put the results into a type. A GF16 value carries a number (.val)
-- and proof that it fits (.property). Each operation must supply both.
-- Subtype.ext lets us compare two such words by comparing their values.
/-- Elements of the PAR2 field GF(2^16). -/
abbrev GF16 := { v : Nat // v < 0x10000 }

namespace GF16

def zero : GF16 := ⟨0, by decide⟩
def one : GF16 := ⟨1, by decide⟩

def add (a b : GF16) : GF16 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 16) a.property b.property⟩
def mul (a b : GF16) : GF16 := ⟨gfMul a.val b.val, by
  have := pRem_lt_pow2 (pMul a.val b.val) poly poly_ne_zero
  rwa [pow2_poly_log2] at this⟩

-- Check the familiar rules. We can swap or regroup operands, zero
-- adds nothing and each word cancels itself. The multiplication rules
-- follow from Poly.lean because we can reduce intermediate results early.
theorem add_comm (a b : GF16) : add a b = add b a :=
  Subtype.ext (Nat.xor_comm a.val b.val)
theorem add_assoc (a b c : GF16) : add (add a b) c = add a (add b c) :=
  Subtype.ext (Nat.xor_assoc a.val b.val c.val)
theorem zero_add (a : GF16) : add zero a = a :=
  Subtype.ext (Nat.zero_xor a.val)
theorem add_zero (a : GF16) : add a zero = a :=
  Subtype.ext (Nat.xor_zero a.val)
theorem add_self (a : GF16) : add a a = zero :=
  Subtype.ext (Nat.xor_self a.val)

theorem mul_comm (a b : GF16) : mul a b = mul b a := Subtype.ext (by
  show gfMul a.val b.val = gfMul b.val a.val
  unfold gfMul; rw [pMul_comm])

theorem mul_assoc (a b c : GF16) : mul (mul a b) c = mul a (mul b c) := Subtype.ext (by
  show gfMul (gfMul a.val b.val) c.val = gfMul a.val (gfMul b.val c.val)
  unfold gfMul
  rw [pRem_pMul_left _ _ _ poly_ne_zero, pRem_pMul_right _ _ _ poly_ne_zero, pMul_assoc])

theorem one_mul (a : GF16) : mul one a = a := Subtype.ext (by
  show gfMul 1 a.val = a.val
  unfold gfMul
  rw [pMul_one_left, pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; exact a.property)])

theorem mul_one (a : GF16) : mul a one = a := by rw [mul_comm, one_mul]
theorem zero_mul (a : GF16) : mul zero a = zero := Subtype.ext (by
  show gfMul 0 a.val = 0
  unfold gfMul
  rw [pMul_zero_left, (pDvd_iff_pRem_eq_zero poly_ne_zero).mp (pDvd_zero poly)])
theorem mul_zero (a : GF16) : mul a zero = zero := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : GF16) : mul a (add b c) = add (mul a b) (mul a c) := Subtype.ext (by
  show gfMul a.val (b.val ^^^ c.val) = gfMul a.val b.val ^^^ gfMul a.val c.val
  unfold gfMul
  rw [pMul_xor_right, pRem_xor _ _ _ poly_ne_zero])

theorem add_mul (a b c : GF16) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem zero_ne_one : zero ≠ one := by decide

-- Now apply the inverse proof to this specific divisor and reduce the
-- inverse itself so that it also fits in a word.
/-- Because `poly = 0x1100B` is irreducible, every nonzero element of `GF16` has a multiplicative inverse. -/
theorem exists_inv (a : GF16) (ha : a ≠ zero) : ∃ b : GF16, mul a b = one := by
  have ha0 : a.val ≠ 0 := fun h => ha (Subtype.ext h)
  have halt : a.val < 2 ^ poly.log2 := by rw [pow2_poly_log2]; exact a.property
  obtain ⟨u, hu⟩ := irred_exists_inv irreducible_poly ha0 halt
  refine ⟨⟨pRem u poly, by
    have := pRem_lt_pow2 u poly poly_ne_zero
    rwa [pow2_poly_log2] at this⟩, Subtype.ext ?_⟩
  show gfMul a.val (pRem u poly) = 1
  unfold gfMul
  rw [pMul_comm, pRem_pMul_left _ _ _ poly_ne_zero, hu]

end GF16

-- A structure groups related facts under one name. Read FieldLaws
-- as a checklist. gf16FieldLaws fills each entry with a proof above.
-- Reference.lean uses the addition and multiplication rules above
-- (not gf16FieldLaws or exists_inv itself) to combine words from
-- several slices.
/-- Pure-Lean bundle of field axioms for a characteristic-2 field. -/
structure FieldLaws (α : Type) (zero one : α) (add mul : α → α → α) : Prop where
  add_comm    : ∀ a b : α, add a b = add b a
  add_assoc   : ∀ a b c : α, add (add a b) c = add a (add b c)
  zero_add    : ∀ a : α, add zero a = a
  add_zero    : ∀ a : α, add a zero = a
  add_self    : ∀ a : α, add a a = zero
  mul_comm    : ∀ a b : α, mul a b = mul b a
  mul_assoc   : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul     : ∀ a : α, mul one a = a
  mul_one     : ∀ a : α, mul a one = a
  zero_mul    : ∀ a : α, mul zero a = zero
  mul_zero    : ∀ a : α, mul a zero = zero
  mul_add     : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  add_mul     : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  zero_ne_one : zero ≠ one
  exists_inv  : ∀ a : α, a ≠ zero → ∃ b : α, mul a b = one

/-- `GF16` satisfies the characteristic-2 field axioms. -/
theorem gf16FieldLaws : FieldLaws GF16 GF16.zero GF16.one GF16.add GF16.mul where
  add_comm    := GF16.add_comm
  add_assoc   := GF16.add_assoc
  zero_add    := GF16.zero_add
  add_zero    := GF16.add_zero
  add_self    := GF16.add_self
  mul_comm    := GF16.mul_comm
  mul_assoc   := GF16.mul_assoc
  one_mul     := GF16.one_mul
  mul_one     := GF16.mul_one
  zero_mul    := GF16.zero_mul
  mul_zero    := GF16.mul_zero
  mul_add     := GF16.mul_add
  add_mul     := GF16.add_mul
  zero_ne_one := GF16.zero_ne_one
  exists_inv  := GF16.exists_inv

end GF16Proof
