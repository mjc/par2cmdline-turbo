/-
  Why check the PAR 2.0 arithmetic in Lean?

  A recovery slice combines words from several input slices. If we use
  the wrong multiplication rule or skip the wrong input constant, the
  recovery bytes can look plausible and still be unusable. We want a
  way to work out the expected values independently of the C++ code.

  Lean is a proof assistant. We write down a rule (def), state what
  must follow from it (theorem), then give steps that Lean checks.
  A theorem about any two 16-bit words covers all pairs. A calculation
  with particular words is an example of how to read that theorem.

  Start with “Recovery Slice packet” in the Parity Volume Set Specification 2.0
  https://parchive.github.io/doc/Parity%20Volume%20Set%20Specification%20v2.0.html#i__134603784_890

  Read the four imported files in order. Follow 0x8000 times 2 from
  the raw bits to one recovery word, then see where the 2 came from.

    1. Poly.lean       Add with XOR, multiply with shifts and take remainders.
    2. Field.lean      Use the chosen divisor to keep each result in 16 bits.
    3. Reference.lean  Choose constants and check what a decoder must do.
    4. Generate.lean   Produce the same constants with a single pass.

  The checked-in header lets C++ use the values without installing Lean.
  What is covered here:
    - GF(2^16) arithmetic mod 0x1100B (shift-and-XOR, irreducibility, inverses)
    - the 31-power reference multiply (`kPow2`)
    - the 32,768 order-65535 input constants (`kInputConstants`) and the
      linear-time generator list matching them
    - conditional recovery: if `R * E_used` equals the identity rows
      selecting the missing slices, `R` restores each missing word
-/
import GF16.Poly
import GF16.Field
import GF16.Reference
import GF16.Generate

-- Read each group below as a check on what a proof assumes. An axiom is
-- a starting assumption. #print axioms lists the ones a theorem relies on,
-- including through other proofs. The info block is the expected output.
-- #guard_msgs fails the build if the actual output changes. For example,
-- leaving a proof unfinished with sorry would add sorryAx to that list.
-- The three names below are standard Lean assumptions about logic.
--
-- First check the bits of the divisor, both ways of multiplying, and
-- the facts that make division by a nonzero word possible.
/--
info: 'GF16Proof.poly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.poly_coeff
/--
info: 'GF16Proof.shiftXorMul_eq_gfMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.shiftXorMul_eq_gfMul
/--
info: 'GF16Proof.irreducible_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.irreducible_poly
/--
info: 'GF16Proof.GF16.exists_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.GF16.exists_inv
/--
info: 'GF16Proof.gf16FieldLaws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.gf16FieldLaws

-- Can the small table supply every product? Check its size, each word's
-- range, the largest index and agreement with both multipliers.
/--
info: 'GF16Proof.refPowers_length' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms GF16Proof.refPowers_length
/--
info: 'GF16Proof.refPowers_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.refPowers_lt
/--
info: 'GF16Proof.pow2_eq_gfPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.pow2_eq_gfPow
/--
info: 'GF16Proof.refMul_uses_only_31_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.refMul_uses_only_31_powers
/--
info: 'GF16Proof.refMul_eq_gfMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.refMul_eq_gfMul
/--
info: 'GF16Proof.refMul_eq_shiftXorMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.refMul_eq_shiftXorMul

-- Does the rule for choosing constants scan the whole cycle and keep the
-- right 32768? Check its length, distinctness and the order of each word.
/--
info: 'GF16Proof.two_order_65535' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.two_order_65535
/--
info: 'GF16Proof.validExponents_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.validExponents_length
/--
info: 'GF16Proof.inputConstants_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.inputConstants_length
/--
info: 'GF16Proof.inputConstants_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.inputConstants_nodup
/--
info: 'GF16Proof.order_65535_iff_isValidExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.order_65535_iff_isValidExp
/--
info: 'GF16Proof.inputConstants_order_65535' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.inputConstants_order_65535

-- Check the complete generated list against the definition and its
-- first eleven values against the example in the specification.
/--
info: 'GF16Proof.fastInputConstants_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.fastInputConstants_eq
/--
info: 'GF16Proof.inputConstants_take_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.inputConstants_take_11

-- Given a decoder with the required property, check the result for
-- one set of input words and then for every word position in a block.
/--
info: 'GF16Proof.repair_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.repair_correct
/--
info: 'GF16Proof.repair_restores_missing_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GF16Proof.repair_restores_missing_blocks
