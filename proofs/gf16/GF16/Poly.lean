/-
  1. How do we add and multiply the bits in a recovery word?

  PAR 2.0, “Recovery Slice packet”, paragraphs 1 and 2
  https://parchive.github.io/doc/Parity%20Volume%20Set%20Specification%20v2.0.html#i__134603784_890

  An input slice is a chunk of a file. A recovery slice holds extra data
  that can help rebuild a missing chunk. To fill one position, PAR2 takes a
  two-byte word from each input slice, multiplies each word by a factor,
  then adds the results. The spec calls for a “16-bit Galois Field (GF)
  with generator 0x0001100B”. That tells us which arithmetic to use.
  It leaves the choice of algorithms to us. These proofs start from 16-bit
  words; anything else is out of scope.

  Start with the bits. Number them from the right, starting at zero.
  Write a term x^k for each bit k that is on (using x^0 = 1 and x^1 = x).
  The letter x just keeps track of the position. We never have to pick
  a number to put in for x.

    bits      positions     polynomial (the list of terms added together)
    0011      0, 1          1 + x
    0101      0, 2          1 + x²
    0110      1, 2          x + x²

  GF(2) means we add the bits in each position modulo two. That is,
  keep the low bit of the sum and discard the carry. Two ones give zero,
  so two copies of a term cancel. Look at the rightmost bit.
  Both inputs have a one there and the result has a zero. In full,
  adding the first two rows gives the third. This is bitwise XOR (^^^).
  Adding the same row again undoes the addition, so subtraction is XOR too.

  The prefix 0x means hexadecimal. Each digit stands for four bits.
  For instance, 0xB is 1011, so it marks positions 3, 1 and 0.

  Follow pMul to see how we get a product, then pRem to see how it fits
  back into a word. Field.lean puts them together using the spec's number.
  The final part here, pEgcd, helps show we can undo multiplication.

  Reading Lean
    Nat holds a nonnegative integer. We use its bits and let intermediate
    results grow as wide as needed. In Lean code ^ means raising to a power
    (unlike C++, where ^ is XOR; Lean writes ^^^ for XOR).
    A def gives a rule. A theorem states a claim, followed by its proof.
    Read up to := (often := by) first. What follows tells Lean how to check it.
    Names in braces are inputs Lean can infer. A name like ha labels a
    fact about a. For example, (ha : a ≠ 0) means we assume a is nonzero.
    Read → as “implies” (or “maps input to output”), ∀ as “for every”, and
    Nat × Nat as a pair of two Nats. Read pMul a b like a function call
    pMul(a, b). A let gives a name to a value. A have gives a name to an
    intermediate fact. An obtain or rcases splits a value or fact into
    cases or parts. ▸ rewrites along an equality, and .mp / .mpr select
    the forward or backward direction of ↔.
-/

namespace GF16Proof

-- >>> drops low bits. Dropping one from a nonzero number makes it smaller,
-- so a loop that keeps doing this must stop. rw rewrites the shift as
-- division by two. exact supplies a proof and omega checks integer bounds.
theorem shr1_lt {a : Nat} (ha : a ≠ 0) : a >>> 1 < a := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)

-- If XOR left zeros everywhere, the inputs agreed everywhere. Pick an
-- arbitrary bit i (intro i) and check all four pairs of bit values (cases).
-- simp_all simplifies each case using the facts we have so far.
theorem eq_of_xor_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun x => x.testBit i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

-- A single bit at position n has value 2^n, always positive.
theorem two_pow_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by omega)

-- These four ways to cancel and reorder terms let later proofs bring
-- matching copies together. A left arrow in rw uses an equality backwards.
theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xor_xor_xor_comm (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b c d, Nat.xor_comm b c, Nat.xor_assoc c b d, ← Nat.xor_assoc]

-- Multiply 3 by 3. Both are 0011, so both represent 1 + x.
-- Read the first number from the right. testBit 0 checks the low bit.
--   Bit 0 of the first 3 is on. Include the second 3.       0011
--   Bit 1 is on. Include a copy shifted left once.          0110
--   XOR those two rows. The two x terms cancel.             0101
-- The product is 5. In pMul we build these rows by dropping one bit
-- from a and shifting b one place left (<<<) on each call. The call
-- returns the later rows in rest, then we include b if bit 0 was on.
/-- Polynomial multiplication in GF(2)[x], recursing on the low bit of `a`. -/
def pMul (a b : Nat) : Nat :=
  if _h : a = 0 then 0
  else
    let rest := pMul (a >>> 1) (b <<< 1)
    if a.testBit 0 then b ^^^ rest else rest
-- Lean requires a reason the recursion ends. Each call decreases a.
termination_by a
decreasing_by
  exact shr1_lt _h

-- With no set bits there are no rows. @[simp] lets Lean use this rule
-- automatically. pMul_step exposes just one row for the proofs below.
@[simp] theorem pMul_zero_left (b : Nat) : pMul 0 b = 0 := by
  unfold pMul; simp

theorem pMul_step {a b : Nat} (ha : a ≠ 0) :
    pMul a b = (if a.testBit 0 then b else 0) ^^^ pMul (a >>> 1) (b <<< 1) := by
  rw [pMul]
  simp only [ha, ↓reduceDIte]
  split <;> simp

-- Every row is zero when b is zero. Induction proves the claim for zero
-- and uses it for smaller inputs (ih) to handle a nonzero a. The dots
-- under by_cases separate the yes and no branches.
@[simp] theorem pMul_zero_right (a : Nat) : pMul a 0 = 0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [pMul_step ha]
      have hz : (0 : Nat) <<< 1 = 0 := by simp
      rw [hz, ih _ (shr1_lt ha)]
      split <;> simp

theorem pMul_one_left (b : Nat) : pMul 1 b = b := by
  rw [pMul_step (by decide)]
  simp

-- Two shifts add their distances in either order. Shifting an XOR moves
-- both rows together, and a left shift never loses a bit because Nat grows.
theorem shiftLeft_succ (a k : Nat) : a <<< (k + 1) = (a <<< k) <<< 1 := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]

theorem shiftLeft_one_comm (a k : Nat) : (a <<< k) <<< 1 = (a <<< 1) <<< k := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]

theorem shiftLeft_xor (a b k : Nat) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i <;> simp [hi]

theorem shiftLeft_ne_zero {a k : Nat} (ha : a ≠ 0) : a <<< k ≠ 0 := by
  rw [Nat.shiftLeft_eq]
  exact Nat.mul_ne_zero ha (Nat.ne_of_gt (two_pow_pos k))

-- Shifting b moves every row of the product. Shifting a instead puts
-- empty rows at the start. Either way the result shifts by k places.
theorem pMul_shiftLeft_right (a b k : Nat) :
    pMul a (b <<< k) = (pMul a b) <<< k := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [pMul_step ha, pMul_step ha, shiftLeft_one_comm, ih _ (shr1_lt ha) (b <<< 1)]
      rw [shiftLeft_xor]
      split <;> simp

theorem pMul_shiftLeft_left (a b k : Nat) :
    pMul (a <<< k) b = (pMul a b) <<< k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    by_cases h0 : a = 0
    · simp [h0]
    · have hne : (a <<< k) <<< 1 ≠ 0 := shiftLeft_ne_zero (shiftLeft_ne_zero h0)
      rw [shiftLeft_succ, pMul_step hne]
      have hbit : ((a <<< k) <<< 1).testBit 0 = false := by
        rw [Nat.testBit_shiftLeft]; simp
      have hshr : ((a <<< k) <<< 1) >>> 1 = a <<< k := by
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; simp
      rw [hbit, hshr, pMul_shiftLeft_right, ih, ← shiftLeft_succ]
      simp

-- We can XOR two words before multiplying, or multiply each and XOR
-- the answers. The right-hand input supplies the rows. For the left-hand
-- input we must also show that selecting the same row twice cancels it.
theorem pMul_xor_right (a b c : Nat) :
    pMul a (b ^^^ c) = pMul a b ^^^ pMul a c := by
  induction a using Nat.strongRecOn generalizing b c with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [pMul_step ha, pMul_step ha, pMul_step ha, shiftLeft_xor, ih _ (shr1_lt ha)]
      cases a.testBit 0
      · simp
      · simp only [↓reduceIte, xor_xor_xor_comm]

theorem pMul_xor_left (a b c : Nat) :
    pMul (a ^^^ b) c = pMul a c ^^^ pMul b c := by
  induction a using Nat.strongRecOn generalizing b c with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hshr : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := by
          apply Nat.eq_of_testBit_eq; intro i
          simp [Nat.testBit_shiftRight, Nat.testBit_xor]
        have hbit : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) :=
          Nat.testBit_xor a b 0
        by_cases hab : a ^^^ b = 0
        · have heq : a = b := eq_of_xor_zero hab
          simp [heq]
        · rw [pMul_step hab, pMul_step ha, pMul_step hb, hshr, hbit, ih _ (shr1_lt ha)]
          cases a.testBit 0 <;> cases b.testBit 0
          · simp
          · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
            rw [xor_left_comm]
          · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
            rw [Nat.xor_comm (pMul (a >>> 1) (c <<< 1)) (pMul (b >>> 1) (c <<< 1)),
                xor_left_comm, Nat.xor_comm]
          · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
            rw [Nat.xor_assoc, xor_left_comm (pMul (a >>> 1) (c <<< 1)) c,
                ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

-- A factor with only bit k set supplies just one shifted copy. For the
-- right-hand factor, compare output bit i on each side. Below k it is
-- zero, at k it is the low bit of a, and above k it comes from the rest.
theorem pMul_pow2_left (k b : Nat) : pMul (1 <<< k) b = b <<< k := by
  rw [pMul_shiftLeft_left, pMul_one_left]

theorem pMul_pow2_right (a k : Nat) : pMul a (1 <<< k) = a <<< k := by
  induction a using Nat.strongRecOn generalizing k with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [pMul_step ha]
      have hsh : (1 <<< k) <<< 1 = 1 <<< (k + 1) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]
        simp [Nat.one_mul, Nat.pow_succ]
      rw [hsh, ih _ (shr1_lt ha) (k + 1)]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hi : k ≤ i
      · have hi_ge : i ≥ k := hi
        rw [decide_eq_true hi_ge, Bool.true_and]
        by_cases heq : i = k
        · subst heq
          have hnot : ¬ (i ≥ i + 1) := by omega
          rw [decide_eq_false hnot, Bool.false_and, Bool.xor_false, Nat.sub_self]
          cases ht : a.testBit 0
          · simp
          · simp [Nat.testBit_shiftLeft]
        · have hgt : i ≥ k + 1 := by omega
          have hsub : i - k = (i - (k + 1)) + 1 := by omega
          rw [decide_eq_true hgt, Bool.true_and, Nat.testBit_shiftRight, hsub]
          cases ht : a.testBit 0
          · simp [Nat.add_comm]
          · simp only [↓reduceIte, Nat.testBit_shiftLeft, decide_eq_true hi_ge, Bool.true_and, hsub]
            have h1 : (1 : Nat).testBit ((i - (k + 1)) + 1) = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq]
              have h2 : 2 ≤ 2 ^ ((i - (k + 1)) + 1) := by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ (i - (k + 1)) + 1)
                simpa using this
              simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ ((i - (k + 1)) + 1))]
            rw [Nat.add_comm 1 (i - (k + 1)), h1, Bool.false_xor]
      · have hnot : ¬ (i ≥ k + 1) := by omega
        have hnot' : ¬ (i ≥ k) := by omega
        rw [decide_eq_false hnot, decide_eq_false hnot',
            Bool.false_and, Bool.false_and, Bool.xor_false]
        cases a.testBit 0
        · simp
        · simp [Nat.testBit_shiftLeft, decide_eq_false hnot']

-- At k = 0 the shift does nothing. This gives multiplication by one.
theorem pMul_one_right (a : Nat) : pMul a 1 = a := by
  have := pMul_pow2_right a 0
  simpa using this

-- Why can we swap the inputs when only a controls the loop? Split a into
-- its low bit and everything above it (hsplit). Use that split in b times a,
-- then compare the two low rows and use ih for the remaining rows.
theorem pMul_comm (a b : Nat) : pMul a b = pMul b a := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [pMul_step ha]
      have hsplit : a = (if a.testBit 0 then 1 else 0) ^^^ ((a >>> 1) <<< 1) := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
          cases a.testBit 0 <;> simp
        | succ i =>
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
          have h1 : (1 : Nat).testBit (i + 1) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : 2 ≤ 2 ^ (i + 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
            simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (i + 1))]
          cases a.testBit 0 <;> simp [h1, Nat.testBit_shiftRight, Nat.add_comm]
      have hrhs : pMul b a = pMul b ((if a.testBit 0 then 1 else 0) ^^^ ((a >>> 1) <<< 1)) :=
        congrArg (pMul b) hsplit
      rw [hrhs, pMul_xor_right, pMul_shiftLeft_right, pMul_shiftLeft_right]
      rw [ih (a >>> 1) (shr1_lt ha) b]
      cases a.testBit 0
      · simp
      · simp [pMul_one_right]

-- For three factors, grouping the first two or the last two gives the
-- same product. hshift moves one shift between factors to align the rows.
theorem pMul_assoc (a b c : Nat) : pMul (pMul a b) c = pMul a (pMul b c) := by
  induction a using Nat.strongRecOn generalizing b c with
  | ind a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [pMul_step ha, pMul_xor_left, pMul_step ha]
      have hshift : pMul (b <<< 1) c = pMul b (c <<< 1) := by
        rw [pMul_shiftLeft_left, pMul_shiftLeft_right]
      rw [ih _ (shr1_lt ha) (b <<< 1) c, hshift]
      cases a.testBit 0
      · simp [pMul_shiftLeft_right]
      · simp [pMul_shiftLeft_right]

-- The degree is the highest occupied position. For example, 0101 has
-- degree 2. Lean calls that position log2. The zero pattern has no top
-- bit, which is why these proofs often ask for evidence that p ≠ 0.
/-- For `p ≠ 0`, bit `p.log2` (the highest set bit) is `true`. -/
theorem testBit_log2 {p : Nat} (hp : p ≠ 0) : p.testBit p.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ p.log2 ≤ p := Nat.log2_self_le hp
  have h2 : p < 2 ^ (p.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h2
  have hpos : 0 < 2 ^ p.log2 := two_pow_pos p.log2
  have hdiv : p / 2 ^ p.log2 = 1 :=
    Nat.le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact h2)))
      ((Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1))
  simp [hdiv]

theorem testBit_gt_log2 {p k : Nat} (h : p.log2 < k) : p.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : p < 2 ^ (p.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (p.log2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h
  have hdiv : p / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

-- Shifting left by k moves the highest one up by k. A right shift
-- moves it down one provided there is still a one left to find.
theorem log2_shiftLeft {p k : Nat} (hp : p ≠ 0) : (p <<< k).log2 = p.log2 + k := by
  have hsh_ne : p <<< k ≠ 0 := shiftLeft_ne_zero hp
  have hlo : 2 ^ (p.log2 + k) ≤ p <<< k := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hp)
  have hhi : p <<< k < 2 ^ (p.log2 + k + 1) := by
    rw [Nat.shiftLeft_eq, show p.log2 + k + 1 = (p.log2 + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (two_pow_pos k)
  have h1 : p.log2 + k ≤ (p <<< k).log2 := (Nat.le_log2 hsh_ne).mpr hlo
  have h2 : (p <<< k).log2 < p.log2 + k + 1 := (Nat.log2_lt hsh_ne).mpr hhi
  omega

theorem log2_shiftRight {p : Nat} (h : p >>> 1 ≠ 0) : (p >>> 1).log2 + 1 = p.log2 := by
  have hp : p ≠ 0 := by intro hp0; simp [hp0] at h
  have hdiv : p >>> 1 = p / 2 := by rw [Nat.shiftRight_eq_div_pow]
  have hlo : 2 ^ (p >>> 1).log2 ≤ p / 2 := hdiv ▸ Nat.log2_self_le h
  have hhi : p / 2 < 2 ^ ((p >>> 1).log2 + 1) := hdiv ▸ Nat.lt_log2_self
  have hlo' : 2 ^ ((p >>> 1).log2 + 1) ≤ p := by rw [Nat.pow_succ]; omega
  have hhi' : p < 2 ^ ((p >>> 1).log2 + 2) := by
    rw [show (p >>> 1).log2 + 2 = ((p >>> 1).log2 + 1) + 1 by omega, Nat.pow_succ]; omega
  have h1 : (p >>> 1).log2 + 1 ≤ p.log2 := (Nat.le_log2 hp).mpr hlo'
  have h2 : p.log2 < (p >>> 1).log2 + 2 := (Nat.log2_lt hp).mpr hhi'
  omega

-- Any set bit at k, even if it is not the highest, puts a lower
-- bound of 2^k on the number. We use this to locate the top bit below.
theorem ge_pow2_of_testBit_true {n k : Nat} (h : n.testBit k = true) : 2 ^ k ≤ n := by
  by_cases hlt : 2 ^ k ≤ n
  · exact hlt
  · have hdiv : n / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv] at h
    simp at h

-- The top bits of the two factors produce the only term at their combined
-- position. For two 16-bit words that position is at most 15 + 15 = 30.
-- This is where the 31 entries in Reference.lean come from.
/-- Exact degree of a product of nonzero polynomials over GF(2). -/
theorem pMul_ne_zero_and_log2 {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    pMul a b ≠ 0 ∧ (pMul a b).log2 = a.log2 + b.log2 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rw [pMul_step ha]
    by_cases h1 : a >>> 1 = 0
    · have ha1 : a = 1 := by
        have := Nat.shiftRight_eq_div_pow a 1
        simp at this; omega
      subst ha1
      simp [hb]
    · have hb' : b <<< 1 ≠ 0 := shiftLeft_ne_zero hb
      obtain ⟨hrest_ne, hrest_deg⟩ := ih _ (shr1_lt ha) h1 hb'
      -- Dropping one bit from a and shifting b up one keep the sum unchanged.
      have hdeg_r : (pMul (a >>> 1) (b <<< 1)).log2 = a.log2 + b.log2 := by
        rw [hrest_deg, log2_shiftLeft hb]
        have := log2_shiftRight h1
        omega
      have ha_pos : 1 ≤ a.log2 := by
        have := log2_shiftRight h1; omega
      -- The unshifted row b cannot reach that top bit, so it survives XOR.
      have htop_r : (pMul (a >>> 1) (b <<< 1)).testBit (a.log2 + b.log2) = true := by
        rw [← hdeg_r]; exact testBit_log2 hrest_ne
      have htop_l : (if a.testBit 0 then b else 0).testBit (a.log2 + b.log2) = false := by
        split
        · exact testBit_gt_log2 (by omega)
        · simp
      have htop : ((if a.testBit 0 then b else 0) ^^^ pMul (a >>> 1) (b <<< 1)).testBit (a.log2 + b.log2) = true := by
        rw [Nat.testBit_xor, htop_l, htop_r]; rfl
      have hne : (if a.testBit 0 then b else 0) ^^^ pMul (a >>> 1) (b <<< 1) ≠ 0 := by
        intro hz; rw [hz] at htop; simp at htop
      -- Neither part can set a higher bit. Together the bounds pin down the degree.
      have hupper : (if a.testBit 0 then b else 0) ^^^ pMul (a >>> 1) (b <<< 1) < 2 ^ (a.log2 + b.log2 + 1) := by
        apply Nat.xor_lt_two_pow
        · split
          · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega))
          · exact two_pow_pos _
        · rw [← hdeg_r]; exact Nat.lt_log2_self
      have hlo : a.log2 + b.log2 ≤ ((if a.testBit 0 then b else 0) ^^^ pMul (a >>> 1) (b <<< 1)).log2 :=
        (Nat.le_log2 hne).mpr (ge_pow2_of_testBit_true htop)
      have hhi : ((if a.testBit 0 then b else 0) ^^^ pMul (a >>> 1) (b <<< 1)).log2 < a.log2 + b.log2 + 1 :=
        (Nat.log2_lt hne).mpr hupper
      exact ⟨hne, by omega⟩

theorem log2_pMul {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (pMul a b).log2 = a.log2 + b.log2 :=
  (pMul_ne_zero_and_log2 ha hb).2

-- Read pDvd d a as “a is a multiple of d”. Prop means a statement,
-- and ∃ q means there is some q. To prove it we give Lean the multiplier
-- and an equality. For example, ⟨0, by simp⟩ uses zero as the multiplier.
-- XOR and multiplication preserve a common factor, so we can track
-- what gets removed during division without storing every step.
/-- Polynomial divisibility over GF(2). -/
def pDvd (d a : Nat) : Prop := ∃ q, a = pMul d q

theorem pDvd_zero (d : Nat) : pDvd d 0 := ⟨0, by simp⟩
theorem pDvd_refl (a : Nat) : pDvd a a := ⟨1, by rw [pMul_one_right]⟩
theorem pDvd_xor {d a b : Nat} (ha : pDvd d a) (hb : pDvd d b) : pDvd d (a ^^^ b) := by
  obtain ⟨qa, rfl⟩ := ha; obtain ⟨qb, rfl⟩ := hb
  exact ⟨qa ^^^ qb, (pMul_xor_right d qa qb).symm⟩
theorem pDvd_mul_left {d a : Nat} (b : Nat) (ha : pDvd d a) : pDvd d (pMul b a) := by
  obtain ⟨q, rfl⟩ := ha
  exact ⟨pMul b q, by rw [← pMul_assoc, pMul_comm b d, pMul_assoc]⟩
theorem pDvd_mul_right {d a : Nat} (b : Nat) (ha : pDvd d a) : pDvd d (pMul a b) := by
  rw [pMul_comm]; exact pDvd_mul_left b ha
theorem pDvd_trans {a b c : Nat} (hab : pDvd a b) (hbc : pDvd b c) : pDvd a c := by
  obtain ⟨q1, rfl⟩ := hab; obtain ⟨q2, rfl⟩ := hbc
  exact ⟨pMul q1 q2, pMul_assoc a q1 q2⟩
theorem log2_le_of_pDvd {d a : Nat} (ha : a ≠ 0) (hd : pDvd d a) : d.log2 ≤ a.log2 := by
  obtain ⟨q, rfl⟩ := hd
  have hd0 : d ≠ 0 := by intro h; simp [h] at ha
  have hq0 : q ≠ 0 := by intro h; simp [h] at ha
  rw [log2_pMul hd0 hq0]; omega

-- Long division answers the question left open by pMul. What should
-- happen to a bit that falls outside a 16-bit word?
--   1. Align the top bit of the divisor b with the top bit of a.
--   2. XOR that shifted copy into a. Both top bits disappear.
--   3. Mark the shift in q, the record of copies used. Repeat until
--      a is zero or its top bit is below the divisor's. What remains is r.
-- For example, multiplying 0x8000 by 2 gives 0x10000 before division.
-- The divisor 0x1100B already lines up. One XOR gives 0x100B, which
-- fits in 16 bits. Simply dropping the high bit would have given zero.
-- Recursive loop helper for pDivMod.
def pDivModGo (fuel a b q : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (q, a)
  | fuel' + 1 =>
    if a = 0 ∨ a.log2 < b.log2 then (q, a)
    else
      let shift := a.log2 - b.log2
      pDivModGo fuel' (a ^^^ (b <<< shift)) b (q ^^^ (1 <<< shift))

-- fuel counts steps left. Clearing a top bit each time gives us enough
-- steps. The b = 0 case gives the function a value on every input.
-- The division guarantees below require a nonzero divisor.
/-- Polynomial Euclidean division over GF(2): returns `(q, r)` with
    `a = pMul b q ^^^ r` and `r < 2 ^ b.log2` (for `b ≠ 0`). -/
def pDivMod (a b : Nat) : Nat × Nat :=
  if b = 0 then (0, a)
  else pDivModGo (a.log2 + 2) a b 0

-- .1 takes the first item (quotient), .2 the second (remainder).
def pDiv (a b : Nat) : Nat := (pDivMod a b).1
def pRem (a b : Nat) : Nat := (pDivMod a b).2

-- Check step 2. No higher bit appears and the two leading ones cancel.
private theorem xor_shift_lt_pow2 {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (hle : b.log2 ≤ a.log2) :
    a ^^^ (b <<< (a.log2 - b.log2)) < 2 ^ a.log2 := by
  let s := b <<< (a.log2 - b.log2)
  have hsh_ne : s ≠ 0 := shiftLeft_ne_zero hb
  have hsh_deg : s.log2 = a.log2 := by rw [log2_shiftLeft hb]; omega
  have hlt_succ : a ^^^ s < 2 ^ (a.log2 + 1) := by
    apply Nat.xor_lt_two_pow Nat.lt_log2_self
    have hs_lt : s < 2 ^ (s.log2 + 1) := Nat.lt_log2_self
    rwa [hsh_deg] at hs_lt
  have htop : (a ^^^ s).testBit a.log2 = false := by
    rw [Nat.testBit_xor, testBit_log2 ha]
    have hs_top : s.testBit a.log2 = true := hsh_deg ▸ testBit_log2 hsh_ne
    rw [hs_top]; rfl
  by_cases hz : a ^^^ s = 0
  · rw [hz]; exact two_pow_pos _
  · have h1 : (a ^^^ s).log2 < a.log2 + 1 := (Nat.log2_lt hz).mpr hlt_succ
    have hne : (a ^^^ s).log2 ≠ a.log2 := by
      intro heq
      have ht := testBit_log2 hz
      rw [heq, htop] at ht
      cases ht
    have hlt_deg : (a ^^^ s).log2 < a.log2 := by omega
    exact (Nat.log2_lt hz).mp hlt_deg

-- Check the whole loop. The original value can always be reconstructed
-- by XORing b times q with what is left in a. Each step adds the same
-- shifted copy to both parts, so the two changes cancel. The ∧ joins
-- that claim to the stopping condition. The ∨ means either case will do.
private theorem pDivModGo_spec (fuel a b q : Nat) (hb : b ≠ 0) (hf : a < 2 ^ fuel) :
    let qr := pDivModGo fuel a b q
    (pMul b qr.1 ^^^ qr.2 = pMul b q ^^^ a) ∧ (qr.2 = 0 ∨ qr.2.log2 < b.log2) := by
  induction fuel generalizing a q with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp [pDivModGo]
  | succ fuel' ih =>
    unfold pDivModGo
    by_cases hstop : a = 0 ∨ a.log2 < b.log2
    · simp [hstop]
    · simp only [hstop, ↓reduceIte]
      have ha : a ≠ 0 := fun h => hstop (Or.inl h)
      have hle : b.log2 ≤ a.log2 := by omega
      have ha_log_lt : a.log2 < fuel' + 1 := (Nat.log2_lt ha).mpr hf
      have ha' : a ^^^ (b <<< (a.log2 - b.log2)) < 2 ^ a.log2 := xor_shift_lt_pow2 ha hb hle
      have hf' : a ^^^ (b <<< (a.log2 - b.log2)) < 2 ^ fuel' :=
        Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨heq, hrem⟩ := ih (a ^^^ (b <<< (a.log2 - b.log2))) (q ^^^ (1 <<< (a.log2 - b.log2))) hf'
      refine ⟨?_, hrem⟩
      rw [heq, pMul_xor_right, pMul_pow2_right, xor_xor_xor_comm]
      rw [Nat.xor_self (b <<< (a.log2 - b.log2)), Nat.xor_zero]

-- Start with q = 0. Multiplying back and adding the remainder recovers
-- the input. A divisor of degree 16 leaves a remainder below 2^16.
theorem pDivMod_spec (a b : Nat) (hb : b ≠ 0) :
    pMul b (pDiv a b) ^^^ pRem a b = a ∧ (pRem a b = 0 ∨ (pRem a b).log2 < b.log2) := by
  unfold pDiv pRem pDivMod
  simp only [hb, ↓reduceIte]
  have hf : a < 2 ^ (a.log2 + 2) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨heq, hrem⟩ := pDivModGo_spec (a.log2 + 2) a b 0 hb hf
  rw [pMul_zero_right, Nat.zero_xor] at heq
  exact ⟨heq, hrem⟩

theorem pRem_lt_pow2 (a b : Nat) (hb : b ≠ 0) : pRem a b < 2 ^ b.log2 := by
  obtain ⟨_, hr⟩ := pDivMod_spec a b hb
  cases hr with
  | inl hz => rw [hz]; exact two_pow_pos _
  | inr hlt =>
    by_cases hz : pRem a b = 0
    · rw [hz]; exact two_pow_pos _
    · exact (Nat.log2_lt hz).mp hlt

-- There is only one possible remainder. If two answers differ by a
-- nonzero multiple of b, their XOR would have to reach the top bit of b.
-- Both answers are already too short, so their XOR must be zero.
theorem pRem_unique {b r1 r2 : Nat}
    (hr1 : r1 < 2 ^ b.log2) (hr2 : r2 < 2 ^ b.log2)
    (h : pDvd b (r1 ^^^ r2)) : r1 = r2 := by
  obtain ⟨q, hq⟩ := h
  by_cases h0 : r1 ^^^ r2 = 0
  · exact eq_of_xor_zero h0
  · have hlt : r1 ^^^ r2 < 2 ^ b.log2 := Nat.xor_lt_two_pow hr1 hr2
    have hdeg_lt : (r1 ^^^ r2).log2 < b.log2 := (Nat.log2_lt h0).mpr hlt
    have hdeg_ge : b.log2 ≤ (r1 ^^^ r2).log2 := log2_le_of_pDvd h0 ⟨q, hq⟩
    omega

-- An input that already fits stays unchanged. An exact multiple leaves
-- zero. The ↔ below means we prove the rule in both directions.
theorem pRem_eq_self {a b : Nat} (hb : b ≠ 0) (ha : a < 2 ^ b.log2) : pRem a b = a := by
  obtain ⟨heq, _⟩ := pDivMod_spec a b hb
  apply pRem_unique (pRem_lt_pow2 a b hb) ha
  refine ⟨pDiv a b, ?_⟩
  have h : pRem a b ^^^ a = pMul b (pDiv a b) := by
    have := xor_cancel_left (pRem a b) (pMul b (pDiv a b))
    rwa [Nat.xor_comm (pRem a b) (pMul b (pDiv a b)), heq] at this
  exact h

theorem pDvd_iff_pRem_eq_zero {a b : Nat} (hb : b ≠ 0) : pDvd b a ↔ pRem a b = 0 := by
  constructor
  · intro hd
    obtain ⟨heq, _⟩ := pDivMod_spec a b hb
    apply pRem_unique (pRem_lt_pow2 a b hb) (two_pow_pos _)
    rw [Nat.xor_zero]
    have hrem : pRem a b = a ^^^ pMul b (pDiv a b) := by
      have := xor_cancel_left (pMul b (pDiv a b)) (pRem a b)
      rw [heq, Nat.xor_comm] at this
      exact this.symm
    rw [hrem]
    exact pDvd_xor hd ⟨pDiv a b, rfl⟩
  · intro h0
    obtain ⟨heq, _⟩ := pDivMod_spec a b hb
    rw [h0, Nat.xor_zero] at heq
    exact ⟨pDiv a b, heq.symm⟩

-- These rules let a program keep its working values small. First show
-- we can reduce each part of an XOR separately. Here “reduce” means
-- keep the remainder after dividing by m.
theorem pRem_xor (a b m : Nat) (hm : m ≠ 0) : pRem (a ^^^ b) m = pRem a m ^^^ pRem b m := by
  obtain ⟨ha, _⟩ := pDivMod_spec a m hm
  obtain ⟨hb, _⟩ := pDivMod_spec b m hm
  obtain ⟨hab, _⟩ := pDivMod_spec (a ^^^ b) m hm
  apply pRem_unique (pRem_lt_pow2 _ m hm)
    (Nat.xor_lt_two_pow (pRem_lt_pow2 a m hm) (pRem_lt_pow2 b m hm))
  refine ⟨pDiv (a ^^^ b) m ^^^ (pDiv a m ^^^ pDiv b m), ?_⟩
  have h1 : pRem a m = a ^^^ pMul m (pDiv a m) := by
    have := xor_cancel_left (pMul m (pDiv a m)) (pRem a m)
    rw [ha, Nat.xor_comm] at this; exact this.symm
  have h2 : pRem b m = b ^^^ pMul m (pDiv b m) := by
    have := xor_cancel_left (pMul m (pDiv b m)) (pRem b m)
    rw [hb, Nat.xor_comm] at this; exact this.symm
  have h3 : pRem (a ^^^ b) m = (a ^^^ b) ^^^ pMul m (pDiv (a ^^^ b) m) := by
    have := xor_cancel_left (pMul m (pDiv (a ^^^ b) m)) (pRem (a ^^^ b) m)
    rw [hab, Nat.xor_comm] at this; exact this.symm
  rw [h1, h2, h3, pMul_xor_right, pMul_xor_right]
  rw [xor_xor_xor_comm a (pMul m (pDiv a m)) b (pMul m (pDiv b m))]
  rw [Nat.xor_comm (a ^^^ b) (pMul m (pDiv (a ^^^ b) m))]
  rw [Nat.xor_assoc, ← Nat.xor_assoc (a ^^^ b) (a ^^^ b), Nat.xor_self, Nat.zero_xor]

-- Two values have the same remainder if their XOR is a multiple of m.
-- In particular, the part discarded by reduction is a multiple of m.
theorem pRem_eq_of_pDvd_xor {a b m : Nat} (hm : m ≠ 0) (h : pDvd m (a ^^^ b)) :
    pRem a m = pRem b m := by
  have hz : pRem (a ^^^ b) m = 0 := (pDvd_iff_pRem_eq_zero hm).mp h
  rw [pRem_xor a b m hm] at hz
  exact eq_of_xor_zero hz

theorem pDvd_self_xor_pRem (a m : Nat) (hm : m ≠ 0) : pDvd m (a ^^^ pRem a m) := by
  obtain ⟨heq, _⟩ := pDivMod_spec a m hm
  refine ⟨pDiv a m, ?_⟩
  have hxor : (pMul m (pDiv a m) ^^^ pRem a m) ^^^ pRem a m = pMul m (pDiv a m) :=
    xor_cancel_right _ _
  rwa [heq] at hxor

-- Multiplying that discarded part still gives a multiple of m. So we
-- can reduce either factor early. Field.lean uses this at every shift.
theorem pRem_pMul_left (a b m : Nat) (hm : m ≠ 0) :
    pRem (pMul (pRem a m) b) m = pRem (pMul a b) m := by
  apply pRem_eq_of_pDvd_xor hm
  rw [← pMul_xor_left, Nat.xor_comm (pRem a m) a]
  exact pDvd_mul_right b (pDvd_self_xor_pRem a m hm)

theorem pRem_pMul_right (a b m : Nat) (hm : m ≠ 0) :
    pRem (pMul a (pRem b m)) m = pRem (pMul a b) m := by
  rw [pMul_comm a (pRem b m), pMul_comm a b]
  exact pRem_pMul_left b a m hm

-- How can we undo a multiplication? Suppose we find u and v such that
-- u times a XOR v times the divisor is 1. Taking the remainder removes
-- the second term. That makes u an inverse of a, a factor that undoes it.
--
-- Divide repeatedly, using the previous divisor and remainder as the next
-- pair. For each current value r we keep two multipliers s and t that
-- rebuild it from the original inputs as (s times a) XOR (t times b).
-- When r1 reaches zero, return r0 and its multipliers. Field.lean shows
-- when that last nonzero value must be 1.
-- Recursive loop helper for pEgcd.
def pEgcdGo (fuel r0 r1 s0 s1 t0 t1 : Nat) : Nat × Nat × Nat :=
  match fuel with
  | 0 => (r0, s0, t0)
  | fuel' + 1 =>
    if r1 = 0 then (r0, s0, t0)
    else
      let qr := pDivMod r0 r1
      pEgcdGo fuel' r1 qr.2 s1 (s0 ^^^ pMul qr.1 s1) t1 (t0 ^^^ pMul qr.1 t1)

-- Initially r0 is a (multipliers 1, 0) and r1 is b (0, 1).
/-- Extended Euclidean algorithm in GF(2)[x]:
    returns `(g, u, v)` such that `pMul u a ^^^ pMul v b = g`, `pDvd g a`, `pDvd g b`. -/
def pEgcd (a b : Nat) : Nat × Nat × Nat :=
  pEgcdGo (b.log2 + 3) a b 1 0 0 1

-- h0 and h1 describe the two rows. hd0 says a factor shared by both
-- rows also divides both original inputs. hf ensures enough steps remain.
private theorem pEgcdGo_spec (fuel r0 r1 s0 s1 t0 t1 a b : Nat)
    (h0 : pMul s0 a ^^^ pMul t0 b = r0)
    (h1 : pMul s1 a ^^^ pMul t1 b = r1)
    (hd0 : ∀ d, pDvd d r0 → pDvd d r1 → pDvd d a ∧ pDvd d b)
    (hf : r1 = 0 ∨ r1.log2 + 1 < fuel) :
    let res := pEgcdGo fuel r0 r1 s0 s1 t0 t1
    pMul res.2.1 a ^^^ pMul res.2.2 b = res.1 ∧ pDvd res.1 a ∧ pDvd res.1 b := by
  induction fuel generalizing r0 r1 s0 s1 t0 t1 with
  | zero =>
    have hr1 : r1 = 0 := by cases hf with | inl h => exact h | inr h => omega
    subst hr1
    have hda := hd0 r0 (pDvd_refl r0) (pDvd_zero r0)
    exact ⟨h0, hda.1, hda.2⟩
  | succ fuel' ih =>
    unfold pEgcdGo
    by_cases hr1 : r1 = 0
    · simp only [hr1, ↓reduceIte]
      subst hr1
      have hda := hd0 r0 (pDvd_refl r0) (pDvd_zero r0)
      exact ⟨h0, hda.1, hda.2⟩
    · simp only [hr1, ↓reduceIte]
      have hspec := pDivMod_spec r0 r1 hr1
      -- Update the multipliers using the same quotient as the division.
      have hbez : pMul (s0 ^^^ pMul (pDiv r0 r1) s1) a ^^^ pMul (t0 ^^^ pMul (pDiv r0 r1) t1) b = pRem r0 r1 := by
        rw [pMul_xor_left, pMul_xor_left, pMul_assoc, pMul_assoc]
        rw [xor_xor_xor_comm, h0, ← pMul_xor_right, h1, pMul_comm (pDiv r0 r1) r1]
        have hxor : (pMul r1 (pDiv r0 r1) ^^^ pRem r0 r1) ^^^ pMul r1 (pDiv r0 r1) = pRem r0 r1 := by
          rw [Nat.xor_comm (pMul r1 (pDiv r0 r1)) (pRem r0 r1), xor_cancel_right]
        rwa [hspec.1] at hxor
      -- Rebuild the old row to check that a shared factor still divides it.
      have hd' : ∀ d, pDvd d r1 → pDvd d (pRem r0 r1) → pDvd d a ∧ pDvd d b := by
        intro d hdr1 hdrem
        have hdr0 : pDvd d r0 := by
          rw [← hspec.1]
          exact pDvd_xor (pDvd_mul_right (pDiv r0 r1) hdr1) hdrem
        exact hd0 d hdr0 hdr1
      -- A nonzero remainder has lower degree, so the smaller step budget works.
      have hf' : pRem r0 r1 = 0 ∨ (pRem r0 r1).log2 + 1 < fuel' := by
        cases hspec.2 with
        | inl hz => exact Or.inl hz
        | inr hlt =>
          cases hf with
          | inl hz1 => exact absurd hz1 hr1
          | inr hlog => exact Or.inr (by omega)
      exact ih r1 (pRem r0 r1) s1 (s0 ^^^ pMul (pDiv r0 r1) s1) t1 (t0 ^^^ pMul (pDiv r0 r1) t1) h1 hbez hd' hf'

-- Read res as (g, (u, v)). We get both the formula for g and evidence
-- that g divides a and b. Next see irred_exists_inv in Field.lean.
theorem pEgcd_spec (a b : Nat) :
    let res := pEgcd a b
    pMul res.2.1 a ^^^ pMul res.2.2 b = res.1 ∧ pDvd res.1 a ∧ pDvd res.1 b := by
  apply pEgcdGo_spec (b.log2 + 3) a b 1 0 0 1 a b
  · rw [pMul_one_left, pMul_zero_left, Nat.xor_zero]
  · rw [pMul_zero_left, pMul_one_left, Nat.zero_xor]
  · intro d ha hb; exact ⟨ha, hb⟩
  · exact Or.inr (by omega)

end GF16Proof
