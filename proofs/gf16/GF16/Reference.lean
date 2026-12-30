/-
  3. How do we get from one multiplication to a recovery word?

  PAR 2.0, “Recovery Slice packet”, computation and constant selection
  https://parchive.github.io/doc/Parity%20Volume%20Set%20Specification%20v2.0.html#i__134603784_890

  The spec says the input slices are “assigned 16-bit constants”.
  The first two get 2 and 4. Follow one word position in both slices.
  Pick recovery exponent 1 so each constant stays unchanged.

    input word    factor    contribution using Field.lean
    0x8000          2       0x100B    (shiftStep in Field.lean; Poly.lean has the long-division example)
    0x0003          4       0x000C    (shift left twice)

  The recovery word is the “sum of the contributions from each input slice”.
  Here that means 0x100B XOR 0x000C = 0x1007. With exponent 0 the factors
  would both be 1, so the same inputs would give 0x8003.

  Below, refMul checks how to compute each product from a small table.
  inputConstants explains where 2 and 4 came from. Finally matVec describes
  how to combine the contributions once someone supplies the factors.
-/
import GF16.Field

namespace GF16Proof

-- A single set bit at position k represents x^k. Reduce it so that
-- even a bit above position 15 gives a word we can store. For example,
-- pow2 16 = 0x100B. List.range 31 starts at 0 and stops just before 31.
-- map applies pow2 to each position. These values go into kPow2.
/-- `pow2 k = x^k mod (x^16 + x^12 + x^3 + x + 1)`. -/
def pow2 (k : Nat) : Nat := pRem (1 <<< k) poly

/-- The 31 powers `x^0 .. x^30` that determine every GF16 product. -/
def refPowers : List Nat := (List.range 31).map pow2

theorem refPowers_length : refPowers.length = 31 := by
  simp [refPowers]

theorem refPowers_lt {v : Nat} (hv : v ∈ refPowers) : v < 0x10000 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  have h := pRem_lt_pow2 (1 <<< k) poly poly_ne_zero
  rwa [pow2_poly_log2] at h

-- To add up a list, start with zero for the empty list [].
-- For a first item and a tail, XOR the item with the sum of the tail.
-- The next proofs let us split a list, reduce each item, or multiply
-- each item separately and still get the same total.
/-- XOR fold helper over a list of `Nat`. -/
def xorList : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ xorList xs

theorem xorList_append (a b : List Nat) : xorList (a ++ b) = xorList a ^^^ xorList b := by
  induction a with
  | nil => simp [xorList]
  | cons x xs ih => simp [xorList, ih, Nat.xor_assoc]

theorem pRem_xorList (m : Nat) (hm : m ≠ 0) (l : List Nat) :
    pRem (xorList l) m = xorList (l.map (fun x => pRem x m)) := by
  induction l with
  | nil => simp [xorList]; exact (pDvd_iff_pRem_eq_zero hm).mp (pDvd_zero m)
  | cons x xs ih => simp [xorList, pRem_xor _ _ m hm, ih]

theorem pMul_xorList_left (b : Nat) (l : List Nat) :
    pMul (xorList l) b = xorList (l.map (fun x => pMul x b)) := by
  induction l with
  | nil => simp [xorList]
  | cons x xs ih => simp [xorList, pMul_xor_left, ih]

theorem pMul_xorList_right (a : Nat) (l : List Nat) :
    pMul a (xorList l) = xorList (l.map (fun x => pMul a x)) := by
  induction l with
  | nil => simp [xorList]
  | cons x xs ih => simp [xorList, pMul_xor_right, ih]

-- For the second input in our example, bitsOf 3 16 gives [0, 1].
-- Turn those positions back into masks 1 and 2. XOR recovers 3.
/-- Decompose a natural number `< 2 ^ n` into the list of its set bit positions. -/
def bitsOf (a n : Nat) : List Nat :=
  (List.range n).filter (fun i => a.testBit i)

-- Prove this for any width n. At width zero only zero fits. For the
-- next width, mask off the new top bit with &&&, reconstruct the low
-- bits using the previous result, then put the top bit back if set.
theorem xor_bitsOf_eq (a n : Nat) (ha : a < 2 ^ n) :
    xorList ((bitsOf a n).map (fun i => 1 <<< i)) = a := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst this; simp [bitsOf, xorList]
  | succ n ih =>
    unfold bitsOf
    rw [List.range_succ, List.filter_append, List.map_append, xorList_append]
    have hlow_eq : ∀ i ∈ List.range n, (a &&& (2 ^ n - 1)).testBit i = a.testBit i := by
      intro i hi
      have hlt : i < n := List.mem_range.mp hi
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      simp [hlt]
    have hfilt : (List.range n).filter (fun i => a.testBit i) =
                 (List.range n).filter (fun i => (a &&& (2 ^ n - 1)).testBit i) := by
      apply List.filter_congr
      intro i hi
      exact (hlow_eq i hi).symm
    have hlow_lt : a &&& (2 ^ n - 1) < 2 ^ n := by
      have : a &&& (2 ^ n - 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n
      rw [this]; exact Nat.mod_lt a (two_pow_pos n)
    have hleft : xorList (((List.range n).filter (fun i => a.testBit i)).map (fun i => 1 <<< i)) =
                 a &&& (2 ^ n - 1) := by
      rw [hfilt]; exact ih (a &&& (2 ^ n - 1)) hlow_lt
    rw [hleft]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor]
    by_cases hk : k < n
    · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      have hright : (xorList (([n].filter (fun i => a.testBit i)).map (fun i => 1 <<< i))).testBit k = false := by
        have hnot : ¬ (k ≥ n) := by omega
        cases htn : a.testBit n
        · simp [htn, xorList]
        · simp [htn, xorList, Nat.testBit_shiftLeft, hnot]
      simp [hk, hright]
    · by_cases hkeq : k = n
      · subst hkeq
        have hlt_bit : (a &&& (2 ^ k - 1)).testBit k = false := by
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp
        rw [hlt_bit, Bool.false_xor]
        cases htn : a.testBit k <;> simp [xorList, htn, Nat.testBit_shiftLeft]
      · have hgt : n + 1 ≤ k := by omega
        have hlt_bit : (a &&& (2 ^ n - 1)).testBit k = false := by
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [(by omega : ¬ k < n)]
        have hhi : a.testBit k = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt
          simp [Nat.div_eq_of_lt (by omega : a < 2 ^ k)]
        have hright : (xorList (([n].filter (fun i => a.testBit i)).map (fun i => 1 <<< i))).testBit k = false := by
          have h1 : (1 : Nat).testBit (k - n) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have h2 : 2 ≤ 2 ^ (k - n) := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ k - n)
              simpa using this
            simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (k - n))]
          cases htn : a.testBit n
          · simp [htn, xorList]
          · simp [htn, xorList, Nat.testBit_shiftLeft, h1]
        simp [hhi, hright]

-- Try the same product, 3 times 4, using just the table. The set
-- positions are [0, 1] and [2]. Pair them to get indices 0+2 and 1+2.
-- The entries are 4 and 8. Their XOR is 12, or 0x000C, as above.
/-- Reference multiply defined purely as the XOR of `x^(i+j)` over set bits
    `i` of `a` and `j` of `b` (for `a, b < 0x10000`, so `i + j ∈ [0, 30]`). -/
def refMul (a b : Nat) : Nat :=
  xorList ((bitsOf a 16).map (fun i =>
    xorList ((bitsOf b 16).map (fun j => pow2 (i + j)))))

-- Replace each input by its one-bit masks. Distribute multiplication
-- over both lists. Two one-bit masks multiply to a single bit at i+j,
-- and reducing that bit gives exactly the entry used by refMul.
/-- Every GF16 product equals the XOR of `pow2 (i + j)` over set bits `i` of `a`
    and `j` of `b`. Since `i, j < 16`, only the 31 values `pow2 0 .. pow2 30` appear. -/
theorem refMul_eq_gfMul {a b : Nat} (ha : a < 0x10000) (hb : b < 0x10000) :
    refMul a b = gfMul a b := by
  unfold gfMul
  have hrew : pMul a b = pMul (xorList ((bitsOf a 16).map (fun i => 1 <<< i)))
                              (xorList ((bitsOf b 16).map (fun j => 1 <<< j))) := by
    rw [xor_bitsOf_eq a 16 ha, xor_bitsOf_eq b 16 hb]
  rw [hrew, pMul_xorList_left, pRem_xorList poly poly_ne_zero, List.map_map, List.map_map]
  unfold refMul
  apply congrArg xorList
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp]
  rw [pMul_xorList_right, pRem_xorList poly poly_ne_zero, List.map_map, List.map_map]
  apply congrArg xorList
  apply List.map_congr_left
  intro j _
  change pow2 (i + j) = pRem (pMul (1 <<< i) (1 <<< j)) poly
  symm
  rw [pMul_pow2_left, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add,
      show 2 ^ (j + i) = 1 <<< (i + j) by rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_comm]]
  rfl

-- Both methods now agree with gfMul, so they agree with each other.
theorem refMul_eq_shiftXorMul {a b : Nat} (ha : a < 0x10000) (hb : b < 0x10000) :
    refMul a b = shiftXorMul a b := by
  rw [refMul_eq_gfMul ha hb, shiftXorMul_eq_gfMul ha hb]

-- Check the largest possible index separately. Neither bit position
-- can exceed 15, so every lookup fits in the 31-entry table.
theorem refMul_uses_only_31_powers {a b i j : Nat}
    (hi : i ∈ bitsOf a 16) (hj : j ∈ bitsOf b 16) :
    i + j < 31 := by
  have hi' : i < 16 := List.mem_range.mp (List.mem_filter.mp hi).1
  have hj' : j < 16 := List.mem_range.mp (List.mem_filter.mp hj).1
  omega

/-! ### Multiplicative order of 2 and the 32768 PAR2 input constants -/

-- Two exponents appear in the spec. Keep them separate.
--   Choose a constant c by raising the word 2 to a candidate exponent e.
--   For a recovery slice with exponent r, use c raised to r as its factor.
-- The divisibility tests below apply to e. The recovery exponent r can
-- be zero, as in the second calculation at the top of this file.
/-- `gfPow a n = a^n` in `GF16`. -/
def gfPow (a n : Nat) : Nat := pPowSpec poly a n

theorem gfPow_zero (a : Nat) : gfPow a 0 = 1 :=
  pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; decide)

-- The two ways of writing a power agree. Shifting a single bit k places
-- and reducing gives the same word as multiplying by 2 k times.
theorem pow2_eq_gfPow (k : Nat) : pow2 k = gfPow 2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pRem (1 <<< (k + 1)) poly = pRem (pMul (gfPow 2 k) 2) poly
    rw [← ih]
    unfold pow2
    rw [pRem_pMul_left _ _ _ poly_ne_zero, pMul_comm,
        show (2 : Nat) = 1 <<< 1 from rfl, pMul_pow2_left]
    congr 1
    simp [Nat.shiftLeft_eq, Nat.pow_succ]

-- One more step multiplies once more. Adding exponents combines runs
-- of multiplication. Multiplying exponents raises a power to a power.
theorem gfPow_succ (a n : Nat) : gfPow a (n + 1) = gfMul (gfPow a n) a := rfl

theorem gfPow_add (a i j : Nat) :
    gfPow a (i + j) = gfMul (gfPow a i) (gfPow a j) :=
  pPowSpec_add poly a i j poly_ne_zero

theorem gfPow_mul (a i j : Nat) :
    gfPow a (i * j) = gfPow (gfPow a i) j :=
  pPowSpec_mul poly a i j poly_ne_zero

theorem gfPow_one_base (n : Nat) : gfPow 1 n = 1 := by
  induction n with
  | zero => exact gfPow_zero 1
  | succ n ih =>
    rw [gfPow_succ, ih]
    unfold gfMul
    rw [pMul_one_left, pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; decide)]

theorem gfPow_lt (a n : Nat) : gfPow a n < 0x10000 := by
  cases n with
  | zero => rw [gfPow_zero]; decide
  | succ k => exact pRem_lt_pow2 _ poly poly_ne_zero |> fun h => by rw [pow2_poly_log2] at h; exact h

theorem gfMul_one_left {a : Nat} (ha : a < 0x10000) : gfMul 1 a = a := by
  unfold gfMul
  rw [pMul_one_left, pRem_eq_self poly_ne_zero (by rw [pow2_poly_log2]; exact ha)]

-- Start at 1 and repeatedly multiply by the same nonzero word.
-- Count the steps until we first reach 1 again. That count is the
-- word's multiplicative order. The spec avoids shorter-cycle constants
-- because they can prevent recovery matrices from being invertible;
-- order 65,535 removes that cause without guaranteeing every recovery
-- set works (for example, constants 2 and 16 with recovery exponents 0
-- and 21845 both yield 350, giving a singular matrix). To check large
-- powers, reuse the squarings from Field.lean. Each doubles the exponent.
-- For example, gfPow_2_p4 uses exponent 2^4 = 16 and yields 4107.
private theorem gfMul_eq_sm {a b c : Nat} (ha : a < 0x10000) (hb : b < 0x10000)
    (h : shiftXorMul a b = c) : gfMul a b = c := by
  rw [← shiftXorMul_eq_gfMul ha hb, h]

private theorem gfPow_two_frob (k : Nat) : gfPow 2 (2 ^ k) = frobPow poly 2 k :=
  (frobPow_eq_pPowSpec poly 2 k poly_ne_zero).symm

private theorem gfPow_2_p0 : gfPow 2 (2 ^ 0) = 2 := by
  rw [gfPow_two_frob, ← frobFast_eq_frobPow (by decide : 2 < 0x10000) 0]; rfl
private theorem gfPow_2_p1 : gfPow 2 (2 ^ 1) = 4 := by
  rw [show 2 ^ 1 = 2 ^ 0 + 2 ^ 0 by decide, gfPow_add, gfPow_2_p0]
  exact gfMul_eq_sm (by decide) (by decide) sq_0
private theorem gfPow_2_p2 : gfPow 2 (2 ^ 2) = 16 := by
  rw [show 2 ^ 2 = 2 ^ 1 + 2 ^ 1 by decide, gfPow_add, gfPow_2_p1]
  exact gfMul_eq_sm (by decide) (by decide) sq_1
private theorem gfPow_2_p3 : gfPow 2 (2 ^ 3) = 256 := by
  rw [show 2 ^ 3 = 2 ^ 2 + 2 ^ 2 by decide, gfPow_add, gfPow_2_p2]
  exact gfMul_eq_sm (by decide) (by decide) sq_2
private theorem gfPow_2_p4 : gfPow 2 (2 ^ 4) = 4107 := by
  rw [show 2 ^ 4 = 2 ^ 3 + 2 ^ 3 by decide, gfPow_add, gfPow_2_p3]
  exact gfMul_eq_sm (by decide) (by decide) sq_3
private theorem gfPow_2_p5 : gfPow 2 (2 ^ 5) = 7166 := by
  rw [show 2 ^ 5 = 2 ^ 4 + 2 ^ 4 by decide, gfPow_add, gfPow_2_p4]
  exact gfMul_eq_sm (by decide) (by decide) sq_4
private theorem gfPow_2_p6 : gfPow 2 (2 ^ 6) = 23588 := by
  rw [show 2 ^ 6 = 2 ^ 5 + 2 ^ 5 by decide, gfPow_add, gfPow_2_p5]
  exact gfMul_eq_sm (by decide) (by decide) sq_5
private theorem gfPow_2_p7 : gfPow 2 (2 ^ 7) = 58951 := by
  rw [show 2 ^ 7 = 2 ^ 6 + 2 ^ 6 by decide, gfPow_add, gfPow_2_p6]
  exact gfMul_eq_sm (by decide) (by decide) sq_6
private theorem gfPow_2_p8 : gfPow 2 (2 ^ 8) = 2863 := by
  rw [show 2 ^ 8 = 2 ^ 7 + 2 ^ 7 by decide, gfPow_add, gfPow_2_p7]
  exact gfMul_eq_sm (by decide) (by decide) sq_7
private theorem gfPow_2_p9 : gfPow 2 (2 ^ 9) = 5790 := by
  rw [show 2 ^ 9 = 2 ^ 8 + 2 ^ 8 by decide, gfPow_add, gfPow_2_p8]
  exact gfMul_eq_sm (by decide) (by decide) sq_8
private theorem gfPow_2_p10 : gfPow 2 (2 ^ 10) = 2680 := by
  rw [show 2 ^ 10 = 2 ^ 9 + 2 ^ 9 by decide, gfPow_add, gfPow_2_p9]
  exact gfMul_eq_sm (by decide) (by decide) sq_9
private theorem gfPow_2_p11 : gfPow 2 (2 ^ 11) = 6016 := by
  rw [show 2 ^ 11 = 2 ^ 10 + 2 ^ 10 by decide, gfPow_add, gfPow_2_p10]
  exact gfMul_eq_sm (by decide) (by decide) sq_10
private theorem gfPow_2_p12 : gfPow 2 (2 ^ 12) = 6951 := by
  rw [show 2 ^ 12 = 2 ^ 11 + 2 ^ 11 by decide, gfPow_add, gfPow_2_p11]
  exact gfMul_eq_sm (by decide) (by decide) sq_11
private theorem gfPow_2_p13 : gfPow 2 (2 ^ 13) = 3429 := by
  rw [show 2 ^ 13 = 2 ^ 12 + 2 ^ 12 by decide, gfPow_add, gfPow_2_p12]
  exact gfMul_eq_sm (by decide) (by decide) sq_12
private theorem gfPow_2_p14 : gfPow 2 (2 ^ 14) = 22093 := by
  rw [show 2 ^ 14 = 2 ^ 13 + 2 ^ 13 by decide, gfPow_add, gfPow_2_p13]
  exact gfMul_eq_sm (by decide) (by decide) sq_13
private theorem gfPow_2_p15 : gfPow 2 (2 ^ 15) = 61638 := by
  rw [show 2 ^ 15 = 2 ^ 14 + 2 ^ 14 by decide, gfPow_add, gfPow_2_p14]
  exact gfMul_eq_sm (by decide) (by decide) sq_14

-- To check that the first return is at 65535, we will need the four
-- prime factors of 65535. The calculations that follow build exponents
-- by adding powers of two. For example, 7 = 1 + 2 + 4.
theorem order_limit : 65535 = 3 * 5 * 17 * 257 := by decide

private theorem two_pow_3 : gfPow 2 3 = 8 := by
  rw [show 3 = 2 ^ 0 + 2 ^ 1 by decide, gfPow_add, gfPow_2_p0, gfPow_2_p1]
  exact gfMul_eq_sm (by decide) (by decide) (by decide)
private theorem two_pow_7 : gfPow 2 7 = 128 := by
  rw [show 7 = 3 + 2 ^ 2 by decide, gfPow_add, two_pow_3, gfPow_2_p2]
  exact gfMul_eq_sm (by decide) (by decide) (by decide)
private theorem two_pow_15 : gfPow 2 15 = 32768 := by
  rw [show 15 = 7 + 2 ^ 3 by decide, gfPow_add, two_pow_7, gfPow_2_p3]
  exact gfMul_eq_sm (by decide) (by decide) (by decide)

theorem two_pow_255 : gfPow 2 255 = 36242 := by
  have h4 : gfPow 2 (15 + 2 ^ 4) = 3583 := by rw [gfPow_add, two_pow_15, gfPow_2_p4]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h5 : gfPow 2 (31 + 2 ^ 5) = 11794 := by rw [gfPow_add, h4, gfPow_2_p5]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h6 : gfPow 2 (63 + 2 ^ 6) = 64294 := by rw [gfPow_add, h5, gfPow_2_p6]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h7 : gfPow 2 (127 + 2 ^ 7) = 36242 := by rw [gfPow_add, h6, gfPow_2_p7]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  exact h7

-- This proves a return to 1. We still have to rule out an earlier one.
theorem two_pow_65535 : gfPow 2 65535 = 1 := by
  have h8 : gfPow 2 (255 + 2 ^ 8) = 2895 := by rw [gfPow_add, two_pow_255, gfPow_2_p8]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h9 : gfPow 2 (511 + 2 ^ 9) = 1340 := by rw [gfPow_add, h8, gfPow_2_p9]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h10 : gfPow 2 (1023 + 2 ^ 10) = 3008 := by rw [gfPow_add, h9, gfPow_2_p10]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h11 : gfPow 2 (2047 + 2 ^ 11) = 34198 := by rw [gfPow_add, h10, gfPow_2_p11]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h12 : gfPow 2 (4095 + 2 ^ 12) = 36535 := by rw [gfPow_add, h11, gfPow_2_p12]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h13 : gfPow 2 (8191 + 2 ^ 13) = 41763 := by rw [gfPow_add, h12, gfPow_2_p13]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h14 : gfPow 2 (16383 + 2 ^ 14) = 30819 := by rw [gfPow_add, h13, gfPow_2_p14]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h15 : gfPow 2 (32767 + 2 ^ 15) = 1 := by rw [gfPow_add, h14, gfPow_2_p15]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  exact h15

-- Divide 65535 by each prime. The four shorter runs end at 350, 7400,
-- 19832 and 36242 (the last one was computed by two_pow_255). Each
-- differs from 1. See two_order_65535 for why four checks suffice.
theorem two_pow_21845 : gfPow 2 21845 = 350 := by
  have h1 : gfPow 2 (2 ^ 0 + 2 ^ 2) = 32 := by rw [gfPow_add, gfPow_2_p0, gfPow_2_p2]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h2 : gfPow 2 (5 + 2 ^ 4) = 8566 := by rw [gfPow_add, h1, gfPow_2_p4]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h3 : gfPow 2 (21 + 2 ^ 6) = 5433 := by rw [gfPow_add, h2, gfPow_2_p6]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h4 : gfPow 2 (85 + 2 ^ 8) = 13064 := by rw [gfPow_add, h3, gfPow_2_p8]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h5 : gfPow 2 (341 + 2 ^ 10) = 54968 := by rw [gfPow_add, h4, gfPow_2_p10]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h6 : gfPow 2 (1365 + 2 ^ 12) = 61676 := by rw [gfPow_add, h5, gfPow_2_p12]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h7 : gfPow 2 (5461 + 2 ^ 14) = 350 := by rw [gfPow_add, h6, gfPow_2_p14]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  exact h7

theorem two_pow_13107 : gfPow 2 13107 = 7400 := by
  have h2 : gfPow 2 (3 + 2 ^ 4) = 32856 := by rw [gfPow_add, two_pow_3, gfPow_2_p4]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h3 : gfPow 2 (19 + 2 ^ 5) = 16830 := by rw [gfPow_add, h2, gfPow_2_p5]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h4 : gfPow 2 (51 + 2 ^ 8) = 31844 := by rw [gfPow_add, h3, gfPow_2_p8]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h5 : gfPow 2 (307 + 2 ^ 9) = 59767 := by rw [gfPow_add, h4, gfPow_2_p9]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h6 : gfPow 2 (819 + 2 ^ 12) = 19164 := by rw [gfPow_add, h5, gfPow_2_p12]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h7 : gfPow 2 (4915 + 2 ^ 13) = 7400 := by rw [gfPow_add, h6, gfPow_2_p13]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  exact h7

theorem two_pow_3855 : gfPow 2 3855 = 19832 := by
  have h4 : gfPow 2 (15 + 2 ^ 8) = 4101 := by rw [gfPow_add, two_pow_15, gfPow_2_p8]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h5 : gfPow 2 (271 + 2 ^ 9) = 17556 := by rw [gfPow_add, h4, gfPow_2_p9]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h6 : gfPow 2 (783 + 2 ^ 10) = 61717 := by rw [gfPow_add, h5, gfPow_2_p10]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  have h7 : gfPow 2 (1807 + 2 ^ 11) = 19832 := by rw [gfPow_add, h6, gfPow_2_p11]; exact gfMul_eq_sm (by decide) (by decide) (by decide)
  exact h7

theorem two_pow_21845_ne_one : gfPow 2 21845 ≠ 1 := by rw [two_pow_21845]; decide
theorem two_pow_13107_ne_one : gfPow 2 13107 ≠ 1 := by rw [two_pow_13107]; decide
theorem two_pow_3855_ne_one : gfPow 2 3855 ≠ 1 := by rw [two_pow_3855]; decide
theorem two_pow_255_ne_one : gfPow 2 255 ≠ 1 := by rw [two_pow_255]; decide

-- A full run leaves the value unchanged. % gives the number of steps
-- left after skipping as many full runs as possible.
theorem gfPow_two_mod (n : Nat) : gfPow 2 (n % 65535) = gfPow 2 n := by
  have hdiv : n = 65535 * (n / 65535) + n % 65535 := (Nat.div_add_mod n 65535).symm
  have hrhs : gfPow 2 n = gfPow 2 (65535 * (n / 65535) + n % 65535) := congrArg (gfPow 2) hdiv
  rw [hrhs, gfPow_add, gfPow_mul, two_pow_65535, gfPow_one_base, gfMul_one_left (gfPow_lt 2 _)]

-- If two run lengths bring us back to 1, so does their greatest common
-- divisor (gcd). Repeatedly remove whole copies of the shorter run from
-- the longer one. This is ordinary division of step counts.
private theorem gfPow_two_gcd (a b : Nat) (ha : gfPow 2 a = 1) (hb : gfPow 2 b = 1) :
    gfPow 2 (Nat.gcd a b) = 1 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases h0 : a = 0
    · subst h0; simpa using hb
    · have hmod : gfPow 2 (b % a) = 1 := by
        have heq : gfPow 2 (a * (b / a) + b % a) = gfPow 2 (b % a) := by
          rw [gfPow_add, gfPow_mul, ha, gfPow_one_base, gfMul_one_left (gfPow_lt 2 _)]
        rw [Nat.div_add_mod b a, hb] at heq
        exact heq.symm
      rw [Nat.gcd_rec]
      exact ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero h0)) a hmod ha

-- Two counts are coprime if their only shared positive divisor is 1.
-- The next proofs check that each of 3, 5, 17 and 257 has only two
-- positive divisors, 1 and itself. Lean writes “d divides p” as d ∣ p.
private theorem coprime_of_dvd_iff {x p : Nat}
    (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hnd : ¬ p ∣ x) : Nat.Coprime x p := by
  unfold Nat.Coprime
  cases hp (Nat.gcd x p) (Nat.gcd_dvd_right x p) with
  | inl h => exact h
  | inr h => exact absurd (h ▸ Nat.gcd_dvd_left x p) hnd

private theorem prime_3_dvd (d : Nat) (hd : d ∣ 3) : d = 1 ∨ d = 3 := by
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hm : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  match d with | 1 => exact Or.inl rfl | 3 => exact Or.inr rfl | 0 | 2 => omega | n + 4 => omega
private theorem prime_5_dvd (d : Nat) (hd : d ∣ 5) : d = 1 ∨ d = 5 := by
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hm : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  match d with | 1 => exact Or.inl rfl | 5 => exact Or.inr rfl | 0 | 2 | 3 | 4 => omega | n + 6 => omega
private theorem prime_17_dvd (d : Nat) (hd : d ∣ 17) : d = 1 ∨ d = 17 := by
  have hle : d ≤ 17 := Nat.le_of_dvd (by decide) hd
  have hm : 17 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  match d with
  | 1 => exact Or.inl rfl | 17 => exact Or.inr rfl
  | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
  | n + 18 => omega
private theorem prime_257_dvd (d : Nat) (hd : d ∣ 257) : d = 1 ∨ d = 257 := by
  have hsmall : ∀ k, k < 17 → 0 < k → 257 % k = 0 → k = 1 := by
    intro k hk1 hk2 hm
    match k with
    | 1 => rfl
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
    | n + 17 => omega
  obtain ⟨q, hq⟩ := hd
  by_cases h1 : d ≤ 16
  · have hpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by decide)
    exact Or.inl (hsmall d (by omega) hpos (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩))
  · have hqle : q ≤ 16 := by
      by_cases h : q ≤ 16
      · exact h
      · have : 17 * 17 ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
        omega
    have hqpos : 0 < q := by
      by_cases h : 0 < q
      · exact h
      · have : q = 0 := by omega
        subst this; simp at hq
    have hq1 : q = 1 :=
      hsmall q (by omega) hqpos (Nat.mod_eq_zero_of_dvd ⟨d, by rw [hq, Nat.mul_comm]⟩)
    right; rw [hq1, Nat.mul_one] at hq; exact hq.symm

-- Assume some earlier return k exists. Then g = gcd(k, 65535) is
-- also a return, and every multiple of g brings us back to 1.
/-- `2` has multiplicative order `65535` in `GF16`. -/
theorem two_order_65535 :
    gfPow 2 65535 = 1 ∧ ∀ k, 0 < k → k < 65535 → gfPow 2 k ≠ 1 := by
  refine ⟨two_pow_65535, ?_⟩
  intro k hk0 hklt hk1
  let g := Nat.gcd k 65535
  have hg1 : gfPow 2 g = 1 := gfPow_two_gcd k 65535 hk1 two_pow_65535
  have hgdvd : g ∣ 65535 := Nat.gcd_dvd_right k 65535
  have hglt : g < 65535 := Nat.lt_of_le_of_lt (Nat.gcd_le_left 65535 hk0) hklt
  have hmul_pow : ∀ d, g ∣ d → gfPow 2 d = 1 := by
    intro d ⟨q, hq⟩
    rw [hq, gfPow_mul, hg1, gfPow_one_base]
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left 65535 hk0
  have hmul : g * (65535 / g) = 65535 := Nat.mul_div_cancel' hgdvd
  have hm_gt : 1 < 65535 / g := by
    by_cases h : 1 < 65535 / g
    · exact h
    · have : 65535 / g ≤ 1 := by omega
      have := Nat.mul_le_mul_left g this
      omega
  -- Since g is smaller than 65535, the quotient 65535/g must contain
  -- at least one of the four prime factors. Call it p.
  have hm_dvd : (65535 / g) ∣ 3 * 5 * 17 * 257 := by
    rw [← order_limit]
    exact ⟨g, by rw [Nat.mul_comm]; exact hmul.symm⟩
  have hcop : 3 ∣ (65535 / g) ∨ 5 ∣ (65535 / g) ∨ 17 ∣ (65535 / g) ∨ 257 ∣ (65535 / g) := by
    by_cases h3 : Nat.gcd (65535 / g) 3 = 3
    · exact Or.inl (h3 ▸ Nat.gcd_dvd_left _ _)
    by_cases h5 : Nat.gcd (65535 / g) 5 = 5
    · exact Or.inr (Or.inl (h5 ▸ Nat.gcd_dvd_left _ _))
    by_cases h17 : Nat.gcd (65535 / g) 17 = 17
    · exact Or.inr (Or.inr (Or.inl (h17 ▸ Nat.gcd_dvd_left _ _)))
    by_cases h257 : Nat.gcd (65535 / g) 257 = 257
    · exact Or.inr (Or.inr (Or.inr (h257 ▸ Nat.gcd_dvd_left _ _)))
    exfalso
    have c3 := coprime_of_dvd_iff prime_3_dvd (fun h => h3 (Nat.gcd_eq_right h))
    have c5 := coprime_of_dvd_iff prime_5_dvd (fun h => h5 (Nat.gcd_eq_right h))
    have c17 := coprime_of_dvd_iff prime_17_dvd (fun h => h17 (Nat.gcd_eq_right h))
    have c257 := coprime_of_dvd_iff prime_257_dvd (fun h => h257 (Nat.gcd_eq_right h))
    have hall := ((c3.mul_right c5).mul_right c17).mul_right c257
    have heq1 : 65535 / g = 1 := hall.eq_one_of_dvd hm_dvd
    omega
  -- Then 65535/p is still a multiple of g. That predicts a return
  -- during one of the four runs we just checked. All four failed to
  -- return, so our assumption about k was impossible.
  have hgdvd_div {p : Nat} (hp : p ∣ 65535 / g) (hpd : p ∣ 65535) : g ∣ 65535 / p := by
    obtain ⟨q, hq⟩ := hp
    refine ⟨q, ?_⟩
    have h2 : p * (65535 / p) = 65535 := Nat.mul_div_cancel' hpd
    have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hpd (by decide)
    have h3 : p * (g * q) = p * (65535 / p) := by
      rw [h2, ← hmul, hq, ← Nat.mul_assoc, Nat.mul_comm p g, Nat.mul_assoc]
    exact (Nat.eq_of_mul_eq_mul_left hp0 h3).symm
  rcases hcop with h | h | h | h
  · exact two_pow_21845_ne_one (hmul_pow 21845 (hgdvd_div h (by decide)))
  · exact two_pow_13107_ne_one (hmul_pow 13107 (hgdvd_div h (by decide)))
  · exact two_pow_3855_ne_one (hmul_pow 3855 (hgdvd_div h (by decide)))
  · exact two_pow_255_ne_one (hmul_pow 255 (hgdvd_div h (by decide)))

-- All returns are now accounted for. Discard complete runs of 65535.
-- A nonzero remainder would give an earlier return.
theorem gfPow_two_eq_one_iff (n : Nat) : gfPow 2 n = 1 ↔ 65535 ∣ n := by
  constructor
  · intro h
    have hm : gfPow 2 (n % 65535) = 1 := by rw [gfPow_two_mod, h]
    have hlt : n % 65535 < 65535 := Nat.mod_lt n (by decide)
    by_cases hz : n % 65535 = 0
    · exact Nat.dvd_of_mod_eq_zero hz
    · exact absurd hm (two_order_65535.2 _ (Nat.pos_of_ne_zero hz) hlt)
  · intro ⟨q, hq⟩
    rw [hq, gfPow_mul, two_pow_65535, gfPow_one_base]

-- If two powers in one run matched, the distance between them would
-- give an early return. Thus different positions give different words.
/-- `2^i` is injective on `0 ≤ i < 65535`. -/
theorem gfPow_two_inj {i j : Nat} (hi : i < 65535) (hj : j < 65535)
    (heq : gfPow 2 i = gfPow 2 j) : i = j := by
  suffices hle : ∀ a b, a ≤ b → b < 65535 → gfPow 2 a = gfPow 2 b → a = b by
    by_cases h : i ≤ j
    · exact hle i j h hj heq
    · exact (hle j i (by omega) hi heq.symm).symm
  intro a b hab hb heqab
  have hcancel : gfPow 2 (b - a) = 1 := by
    have ha_ne : gfPow 2 a ≠ 0 := by
      intro hz
      have hmul : gfPow 2 65535 = gfMul (gfPow 2 a) (gfPow 2 (65535 - a)) := by
        rw [← gfPow_add, show a + (65535 - a) = 65535 by omega]
      rw [two_pow_65535, hz] at hmul
      unfold gfMul at hmul
      rw [pMul_zero_left, (pDvd_iff_pRem_eq_zero poly_ne_zero).mp (pDvd_zero poly)] at hmul
      omega
    have ha_lt : gfPow 2 a < 2 ^ poly.log2 := by rw [pow2_poly_log2]; exact gfPow_lt 2 a
    obtain ⟨u, hu⟩ := irred_exists_inv irreducible_poly ha_ne ha_lt
    have h1 : gfMul u (gfPow 2 b) = gfMul u (gfPow 2 a) := by rw [heqab]
    have h2 : gfMul u (gfPow 2 b) = gfMul (gfMul u (gfPow 2 a)) (gfPow 2 (b - a)) := by
      have : gfPow 2 b = gfMul (gfPow 2 a) (gfPow 2 (b - a)) := by
        rw [← gfPow_add, show a + (b - a) = b by omega]
      rw [this]
      unfold gfMul
      rw [pRem_pMul_left _ _ _ poly_ne_zero, pRem_pMul_right _ _ _ poly_ne_zero, pMul_assoc]
    rw [h2] at h1
    have hua : gfMul u (gfPow 2 a) = 1 := hu
    rw [hua, gfMul_one_left (gfPow_lt 2 (b - a))] at h1
    exact h1
  by_cases hz : b - a = 0
  · omega
  · exact absurd hcancel (two_order_65535.2 (b - a) (Nat.pos_of_ne_zero hz) (by omega))

-- Apply the spec's four remainder tests to the candidate exponent.
-- For e = 1, 2, 3, 4 the powers are 2, 4, 8, 16. Skip 8 because its
-- exponent 3 is divisible by 3. The first three constants are 2, 4, 16.
/-- Valid PAR2 input-constant exponent: not divisible by 3, 5, 17, or 257. -/
def isValidExp (e : Nat) : Bool :=
  (e % 3 != 0) && (e % 5 != 0) && (e % 17 != 0) && (e % 257 != 0)

-- Passing all four tests means sharing no prime factor with 65535.
theorem isValidExp_iff_coprime (e : Nat) :
    isValidExp e = true ↔ Nat.Coprime e 65535 := by
  unfold isValidExp Nat.Coprime
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  rw [order_limit]
  constructor
  · intro ⟨⟨⟨h3, h5⟩, h17⟩, h257⟩
    have hprime {p : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hmod : e % p ≠ 0) : Nat.Coprime e p :=
      coprime_of_dvd_iff hp (fun h => hmod (Nat.mod_eq_zero_of_dvd h))
    exact (((hprime prime_3_dvd h3).mul_right (hprime prime_5_dvd h5)).mul_right
      (hprime prime_17_dvd h17)).mul_right (hprime prime_257_dvd h257)
  · intro hcop
    have hnot {p : Nat} (hp : p ∣ 3 * 5 * 17 * 257) (hp2 : 1 < p) : e % p ≠ 0 := by
      intro hmod
      have hpe : p ∣ e := Nat.dvd_of_mod_eq_zero hmod
      have hpg : p ∣ Nat.gcd e (3 * 5 * 17 * 257) := Nat.dvd_gcd hpe hp
      rw [hcop] at hpg
      have := Nat.le_of_dvd (by decide) hpg
      omega
    exact ⟨⟨⟨hnot (by decide) (by decide), hnot (by decide) (by decide)⟩,
             hnot (by decide) (by decide)⟩, hnot (by decide) (by decide)⟩

-- Walk through 0 to 65534 in order, keep the passing exponents and
-- replace each one with its power. This gives the constants in assignment
-- order. Matching them to actual files and slices is up to the caller.
/-- Valid exponents `< 65535` (32768 elements). -/
def validExponents : List Nat := (List.range 65535).filter isValidExp

/-- The 32768 PAR2 input constants, in order of increasing exponent.
    `noncomputable` prevents compiled code from calling the slow quadratic
    spec definition; `Generate.lean` provides `fastInputConstants` (proven
    equal via `fastInputConstants_eq`). -/
noncomputable def inputConstants : List Nat := validExponents.map (gfPow 2)

-- The spec says “There are 32768 valid constants.” We can check the
-- count without evaluating thousands of powers. Count the exponents
-- that pass, then show their powers stay distinct.
/-- Count multiples of `d > 0` in `[0, n)`. Only the multiple-of-`d` case
    `countMult (d * t) d = t` is proved here (`countMult_mul`). -/
private def countMult (n d : Nat) : Nat :=
  ((List.range n).filter (fun x => x % d == 0)).length

private theorem sum_ind_eq_count {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x then (1 : Int) else 0)).sum = ((l.filter p).length : Int) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases p x <;> simp <;> omega

-- Every group of d consecutive numbers starting at a multiple of d
-- contains exactly one multiple. The first group starts at zero.
private theorem countMult_mul (d t : Nat) (hd : 0 < d) :
    countMult (d * t) d = t := by
  unfold countMult
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append, ih]
    have hblock : ((List.range d).map (d * t + ·)).filter (fun x => x % d == 0) =
                  [d * t] := by
      rw [List.filter_map]
      cases d with
      | zero => omega
      | succ d' =>
        rw [List.range_succ_eq_map, List.filter_cons]
        have h0 : ((fun x => x % (d' + 1) == 0) ∘ fun y => (d' + 1) * t + y) 0 = true := by
          simp
        simp only [h0, ↓reduceIte, List.map_cons, Nat.add_zero]
        have hrest : ((List.range d').map Nat.succ).filter
            ((fun x => x % (d' + 1) == 0) ∘ fun y => (d' + 1) * t + y) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          have hz_lt : z < d' := List.mem_range.mp hz
          simp only [Function.comp, beq_iff_eq]
          rw [Nat.mul_add_mod]
          have hmod : Nat.succ z % (d' + 1) = Nat.succ z := Nat.mod_eq_of_lt (by omega)
          omega
        rw [hrest]; simp
    rw [hblock, List.length_singleton]

-- A number rejected by both 3 and 5 is a multiple of 15. The same
-- rule works for any pair of divisors with no shared prime factor.
private theorem dvd_and_iff {a b x : Nat} (hcop : Nat.Coprime a b) :
    (x % a == 0 && x % b == 0) = (x % (a * b) == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨ha, hb⟩
    exact Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb))
  · intro hab
    have hd : a * b ∣ x := Nat.dvd_of_mod_eq_zero hab
    exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right a b) hd),
           Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left b a) hd)⟩

private theorem sum_int_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_int_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_count_dvd (d : Nat) (hd : 0 < d) (hdvd : d ∣ 65535) :
    ((List.range 65535).map (fun x => if x % d == 0 then (1 : Int) else 0)).sum = (65535 / d : Nat) := by
  rw [sum_ind_eq_count]
  have hmul : d * (65535 / d) = 65535 := Nat.mul_div_cancel' hdvd
  change (countMult 65535 d : Int) = (65535 / d : Nat)
  rw [← hmul, countMult_mul d _ hd, Nat.mul_div_cancel_left _ hd]

-- Start with 65535 candidates. Subtract each group of failures.
-- This subtracts multiples of 15 twice, so add the overlaps back. Correct
-- for triple and four-way overlaps the same way. The expression hpt checks
-- the accounting for one candidate x. ind gives 1 for a match and 0
-- otherwise. φ(65535) is Euler's totient: the count of numbers in
-- [0, 65535) coprime to 65535.
/-- Fast kernel proof that `φ(65535) = 32768` via inclusion-exclusion on
    `65535 = 3 * 5 * 17 * 257`. -/
theorem validExponents_length : validExponents.length = 32768 := by
  let L := List.range 65535
  let ind (d : Nat) (x : Nat) : Int := if x % d == 0 then 1 else 0
  have hpt : ∀ x,
      (if isValidExp x then (1 : Int) else 0) =
        1 - ind 3 x - ind 5 x - ind 17 x - ind 257 x
        + ind 15 x + ind 51 x + ind 771 x + ind 85 x + ind 1285 x + ind 4369 x
        - ind 255 x - ind 3855 x - ind 13107 x - ind 21845 x
        + ind 65535 x := by
    intro x
    have h15 : (x % 3 == 0 && x % 5 == 0) = (x % 15 == 0) := dvd_and_iff (by decide)
    have h51 : (x % 3 == 0 && x % 17 == 0) = (x % 51 == 0) := dvd_and_iff (by decide)
    have h771 : (x % 3 == 0 && x % 257 == 0) = (x % 771 == 0) := dvd_and_iff (by decide)
    have h85 : (x % 5 == 0 && x % 17 == 0) = (x % 85 == 0) := dvd_and_iff (by decide)
    have h1285 : (x % 5 == 0 && x % 257 == 0) = (x % 1285 == 0) := dvd_and_iff (by decide)
    have h4369 : (x % 17 == 0 && x % 257 == 0) = (x % 4369 == 0) := dvd_and_iff (by decide)
    have h255 : (x % 15 == 0 && x % 17 == 0) = (x % 255 == 0) := dvd_and_iff (by decide)
    have h3855 : (x % 15 == 0 && x % 257 == 0) = (x % 3855 == 0) := dvd_and_iff (by decide)
    have h13107 : (x % 51 == 0 && x % 257 == 0) = (x % 13107 == 0) := dvd_and_iff (by decide)
    have h21845 : (x % 85 == 0 && x % 257 == 0) = (x % 21845 == 0) := dvd_and_iff (by decide)
    have h65535 : (x % 255 == 0 && x % 257 == 0) = (x % 65535 == 0) := dvd_and_iff (by decide)
    unfold isValidExp ind
    simp only [← h65535, ← h21845, ← h13107, ← h3855, ← h255,
               ← h4369, ← h1285, ← h85, ← h771, ← h51, ← h15]
    have hne_eq : ∀ a b : Nat, (a != b) = !(a == b) := fun a b => rfl
    simp only [hne_eq]
    cases (x % 3 == 0) <;> cases (x % 5 == 0) <;> cases (x % 17 == 0) <;> cases (x % 257 == 0) <;>
      simp
  -- Sum over all candidates. Replace each group by its size, dividing
  -- 65535 by the corresponding divisor. The result is 32768.
  have hsum := congrArg (fun f => (L.map f).sum) (funext hpt)
  rw [sum_ind_eq_count] at hsum
  simp only [sum_int_add, sum_int_sub] at hsum
  have hconst : (L.map (fun _ => (1 : Int))).sum = 65535 := by
    change ((List.range 65535).map (fun _ => (1 : Int))).sum = 65535
    have : ∀ n, ((List.range n).map (fun _ => (1 : Int))).sum = n := by
      intro n; induction n with | zero => simp | succ n ih => simp [List.range_succ, ih]
    exact this 65535
  dsimp only [L, ind] at hsum
  rw [hconst,
    sum_count_dvd 3 (by decide) (by decide),
    sum_count_dvd 5 (by decide) (by decide),
    sum_count_dvd 17 (by decide) (by decide),
    sum_count_dvd 257 (by decide) (by decide),
    sum_count_dvd 15 (by decide) (by decide),
    sum_count_dvd 51 (by decide) (by decide),
    sum_count_dvd 771 (by decide) (by decide),
    sum_count_dvd 85 (by decide) (by decide),
    sum_count_dvd 1285 (by decide) (by decide),
    sum_count_dvd 4369 (by decide) (by decide),
    sum_count_dvd 255 (by decide) (by decide),
    sum_count_dvd 3855 (by decide) (by decide),
    sum_count_dvd 13107 (by decide) (by decide),
    sum_count_dvd 21845 (by decide) (by decide),
    sum_count_dvd 65535 (by decide) (by decide)] at hsum
  change (validExponents.length : Int) = 32768 at hsum
  omega

-- Mapping every exponent to a word keeps the length. Because the
-- exponents are distinct and all lie within one run, no word repeats.
/-- There are `32768` PAR2 input constants. -/
theorem inputConstants_length : inputConstants.length = 32768 := by
  unfold inputConstants
  rw [List.length_map, validExponents_length]

/-- All 32768 input constants are distinct. -/
theorem inputConstants_nodup : inputConstants.Nodup := by
  unfold inputConstants
  have hgo : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < 65535) → (l.map (gfPow 2)).Nodup := by
    intro l hnd hlt
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun y hy => hlt y (by simp [hy]))⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      have : y = x := gfPow_two_inj (hlt y (by simp [hy])) (hlt x (by simp)) hfy
      exact hx (this ▸ hy)
  exact hgo validExponents (List.nodup_range.filter _) (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)

-- Why do the tests select exactly the right constants? Multiplying
-- by 2^e advances e positions at a time in the run of powers of 2.
-- For example, steps of 3 get back to 1 after just 21845 steps.
-- Order 65,535 avoids shorter cycles that can make recovery matrices
-- singular, though it does not guarantee invertibility on its own:
-- constants 2 and 16 with recovery exponents 0 and 21845 both yield
-- 350, making the 2x2 matrix singular.
/-- A power `2^e` has multiplicative order `65535` if and only if `isValidExp e = true`. -/
theorem order_65535_iff_isValidExp (e : Nat) :
    (gfPow (gfPow 2 e) 65535 = 1 ∧ ∀ k, 0 < k → k < 65535 → gfPow (gfPow 2 e) k ≠ 1) ↔
      isValidExp e = true := by
  rw [isValidExp_iff_coprime]
  constructor
  -- First direction. If e shares a divisor g > 1 with 65535, then
  -- 65535/g steps already take us a whole number of times around.
  -- That contradicts the claim that the first return takes 65535 steps.
  · intro ⟨_, hmin⟩
    have hg_pos : 0 < Nat.gcd e 65535 := Nat.gcd_pos_of_pos_right e (by decide)
    have hg_dvd : Nat.gcd e 65535 ∣ 65535 := Nat.gcd_dvd_right e 65535
    have hq_pos : 0 < 65535 / Nat.gcd e 65535 :=
      Nat.div_pos (Nat.le_of_dvd (by decide) hg_dvd) hg_pos
    have hpow : gfPow (gfPow 2 e) (65535 / Nat.gcd e 65535) = 1 := by
      rw [← gfPow_mul]
      refine (gfPow_two_eq_one_iff _).mpr ?_
      have he_dvd : Nat.gcd e 65535 ∣ e := Nat.gcd_dvd_left e 65535
      refine ⟨e / Nat.gcd e 65535, ?_⟩
      calc e * (65535 / Nat.gcd e 65535)
          = (Nat.gcd e 65535 * (e / Nat.gcd e 65535)) * (65535 / Nat.gcd e 65535) := by
              rw [Nat.mul_div_cancel' he_dvd]
        _ = (Nat.gcd e 65535 * (65535 / Nat.gcd e 65535)) * (e / Nat.gcd e 65535) := by
              rw [Nat.mul_assoc, Nat.mul_comm (e / Nat.gcd e 65535), ← Nat.mul_assoc]
        _ = 65535 * (e / Nat.gcd e 65535) := by
              rw [Nat.mul_div_cancel' hg_dvd]
    unfold Nat.Coprime
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hg_pos) with
    | inl h1 => exact h1.symm
    | inr hg_gt1 =>
      have hq_lt : 65535 / Nat.gcd e 65535 < 65535 := Nat.div_lt_self (by decide) hg_gt1
      exact False.elim (hmin _ hq_pos hq_lt hpow)
  -- Other direction. When e and 65535 are coprime, e times k can
  -- only be a multiple of 65535 if k itself is a multiple of 65535.
  · intro hcop
    constructor
    · rw [← gfPow_mul, Nat.mul_comm, gfPow_mul, two_pow_65535, gfPow_one_base]
    · intro k hk0 hklt hck
      rw [← gfPow_mul] at hck
      have hdvd : 65535 ∣ e * k := (gfPow_two_eq_one_iff (e * k)).mp hck
      have hk_dvd : 65535 ∣ k := hcop.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd hk0 hk_dvd
      omega

/-- Every input constant has multiplicative order `65535`. -/
theorem inputConstants_order_65535 {c : Nat} (hc : c ∈ inputConstants) :
    gfPow c 65535 = 1 ∧ ∀ k, 0 < k → k < 65535 → gfPow c k ≠ 1 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact (order_65535_iff_isValidExp e).mpr (List.mem_filter.mp he).2

-- Now return to the example at the top. If the second input is lost,
-- XOR the known first contribution into 0x1007. That leaves 0x000C.
-- Multiply by the inverse of 4 to recover 0x0003. The proof below
-- generalizes this recovery step to many words and many missing inputs.
/-! ### Conditional repair correctness theorem -/

-- gfSum adds words. We need to split and reorder sums because a
-- repair combines words that are themselves sums. The following rules
-- let us group terms by input slice instead of by recovery slice.
/-- Sum of a finite list of `GF16` elements. -/
def gfSum : List GF16 → GF16
  | [] => GF16.zero
  | x :: xs => GF16.add x (gfSum xs)

theorem gfSum_map_zero {α : Type} (l : List α) :
    gfSum (l.map (fun _ => GF16.zero)) = GF16.zero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [gfSum, ih, GF16.zero_add]

theorem gfSum_map_add {α : Type} (l : List α) (f g : α → GF16) :
    gfSum (l.map (fun x => GF16.add (f x) (g x))) =
      GF16.add (gfSum (l.map f)) (gfSum (l.map g)) := by
  induction l with
  | nil => simp [gfSum, GF16.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, gfSum, ih]
    rw [GF16.add_assoc, ← GF16.add_assoc (g x), GF16.add_comm (g x), GF16.add_assoc, ← GF16.add_assoc]

theorem gfSum_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → GF16) :
    gfSum (la.map (fun a => gfSum (lb.map (fun b => f a b)))) =
      gfSum (lb.map (fun b => gfSum (la.map (fun a => f a b)))) := by
  induction la with
  | nil => simp [gfSum, gfSum_map_zero]
  | cons a as ih =>
    simp only [List.map_cons, gfSum, ih]
    rw [← gfSum_map_add]

theorem gfMul_gfSum_left {α : Type} (c : GF16) (l : List α) (f : α → GF16) :
    GF16.mul c (gfSum (l.map f)) = gfSum (l.map (fun x => GF16.mul c (f x))) := by
  induction l with
  | nil => simp [gfSum, GF16.mul_zero]
  | cons x xs ih => simp [gfSum, GF16.mul_add, ih]

theorem gfMul_gfSum_right {α : Type} (c : GF16) (l : List α) (f : α → GF16) :
    GF16.mul (gfSum (l.map f)) c = gfSum (l.map (fun x => GF16.mul (f x) c)) := by
  rw [GF16.mul_comm, gfMul_gfSum_left]
  congr 1; apply List.map_congr_left; intro x _; exact GF16.mul_comm c (f x)

-- A matrix is a table of factors. Fin n is an index from 0 through n−1.
-- Read A i j as the entry in row i, column j. Each row describes one
-- output. matMul combines two tables into one by summing products along
-- their shared dimension k.
/-- Matrix multiplication over `GF16`. -/
def matMul {r k c : Nat} (A : Fin r → Fin k → GF16) (B : Fin k → Fin c → GF16) :
    Fin r → Fin c → GF16 :=
  fun i j => gfSum ((List.finRange k).map (fun l => GF16.mul (A i l) (B l j)))

-- matVec takes one word per input slice. For each row, multiply each
-- word by its column's factor and add the products. Our row [2, 4]
-- applied to [0x8000, 0x0003] gives the single output 0x1007.
/-- Matrix-vector multiplication over `GF16`. -/
def matVec {r c : Nat} (A : Fin r → Fin c → GF16) (v : Fin c → GF16) :
    Fin r → GF16 :=
  fun i => gfSum ((List.finRange c).map (fun j => GF16.mul (A i j) (v j)))

-- Apply B to the words, then A to those results. Expand both sums
-- and regroup by input. This gives the same result as combining the
-- tables first. funext i means we check one arbitrary output at a time.
theorem matVec_matVec {r k c : Nat} (A : Fin r → Fin k → GF16)
    (B : Fin k → Fin c → GF16) (x : Fin c → GF16) :
    matVec A (matVec B x) = matVec (matMul A B) x := by
  funext i
  unfold matVec matMul
  have hlhs :
      gfSum ((List.finRange k).map (fun l => GF16.mul (A i l) (gfSum ((List.finRange c).map (fun j => GF16.mul (B l j) (x j)))))) =
      gfSum ((List.finRange k).map (fun l => gfSum ((List.finRange c).map (fun j => GF16.mul (A i l) (GF16.mul (B l j) (x j)))))) := by
    congr 1; apply List.map_congr_left; intro l _; exact gfMul_gfSum_left _ _ _
  rw [hlhs, gfSum_comm]
  congr 1; apply List.map_congr_left; intro j _
  rw [gfMul_gfSum_right]
  congr 1; apply List.map_congr_left; intro l _
  exact (GF16.mul_assoc (A i l) (B l j) (x j)).symm

-- Read hinv as a requirement on the proposed decoder R. In the example
-- E_used could have rows [1, 0] (the surviving first input) and [2, 4]
-- (the recovery slice), and the desired row is [0, 1] (the missing
-- second input). The proof accepts any tables satisfying the equality.
-- It leaves open how to construct the PAR2 rows, find R, or decide
-- whether R exists.
/-- Conditional repair correctness theorem:
    For any matrices `E_used`, `E_missing`, and `R` with `R * E_used = E_missing`,
    applying `R` to `E_used * x` yields `E_missing * x` for every `x` (where `x`
    holds one word per slice). `repair_correct` does not require `E_missing` to
    consist of identity rows; `repair_restores_missing_blocks` supplies
    `identityRows` to select the missing slices. -/
theorem repair_correct {n u m : Nat}
    (E_used : Fin u → Fin n → GF16)
    (E_missing : Fin m → Fin n → GF16)
    (R : Fin m → Fin u → GF16)
    (hinv : matMul R E_used = E_missing)
    (x : Fin n → GF16) :
    matVec R (matVec E_used x) = matVec E_missing x := by
  rw [matVec_matVec, hinv]

-- A row like [0, 1] returns just the second input. The proof checks
-- that the selected column occurs once and all other terms are zero.
/-- m-row identity selector helper: `E_missing` with row `i` selecting input `idx i`. -/
def identityRows {n m : Nat} (idx : Fin m → Fin n) : Fin m → Fin n → GF16 :=
  fun i j => if j = idx i then GF16.one else GF16.zero

theorem matVec_identityRows {n m : Nat} (idx : Fin m → Fin n) (x : Fin n → GF16) (i : Fin m) :
    matVec (identityRows idx) x i = x (idx i) := by
  unfold matVec identityRows
  have hsingle : ∀ (l : List (Fin n)) (t : Fin n),
      l.Nodup → t ∈ l →
      gfSum (l.map (fun j => GF16.mul (if j = t then GF16.one else GF16.zero) (x j))) = x t := by
    intro l t hnd hmem
    induction l with
    | nil => cases hmem
    | cons a as ih =>
      simp only [List.map_cons, gfSum]
      have hnd_as := (List.nodup_cons.mp hnd).2
      have hnot := (List.nodup_cons.mp hnd).1
      by_cases hat : a = t
      · subst hat
        have hzero : gfSum (as.map (fun j => GF16.mul (if j = a then GF16.one else GF16.zero) (x j))) = GF16.zero := by
          have : as.map (fun j => GF16.mul (if j = a then GF16.one else GF16.zero) (x j)) =
                 as.map (fun _ => GF16.zero) := by
            apply List.map_congr_left; intro j hj
            have hne : j ≠ a := fun h => hnot (h ▸ hj)
            simp [hne, GF16.zero_mul]
          rw [this, gfSum_map_zero]
        simp [GF16.one_mul, hzero, GF16.add_zero]
      · have ht_as : t ∈ as := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hat
          | inr h => exact h
        simp [hat, GF16.zero_mul, GF16.zero_add, ih hnd_as ht_as]
  exact hsingle (List.finRange n) (idx i) (List.nodup_finRange n) (List.mem_finRange (idx i))

-- Finally fix any word offset p. Take the word at p from every slice,
-- apply the previous result, and select missing slice i. Since p was
-- arbitrary, the equality holds at every word position in that slice.
/-- Corollary for arbitrary multi-word blocks: if `R * E_used = identityRows missingIdx`,
    then for every missing block `i` and every 16-bit word offset `p`, `R` recovers
    `blocks (missingIdx i) p`. -/
theorem repair_restores_missing_blocks {n u m w : Nat}
    (E_used : Fin u → Fin n → GF16)
    (missingIdx : Fin m → Fin n)
    (R : Fin m → Fin u → GF16)
    (hinv : matMul R E_used = identityRows missingIdx)
    (blocks : Fin n → Fin w → GF16)
    (i : Fin m) (p : Fin w) :
    matVec R (matVec E_used (fun j => blocks j p)) i = blocks (missingIdx i) p := by
  have h := congrFun (repair_correct E_used (identityRows missingIdx) R hinv (fun j => blocks j p)) i
  rw [h, matVec_identityRows]

end GF16Proof
