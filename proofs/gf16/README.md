# PAR2 GF(2^16) Reference Proofs (Lean 4)

Lean 4 is a proof assistant: every `theorem` is a mathematical claim whose proof is checked step-by-step by Lean's kernel before the build succeeds. This standalone project uses pure Lean 4 core (no Mathlib, no `sorry`, no `native_decide`, no `bv_decide`) to check the PAR 2.0 GF(2^16) math once, offline, and emit a plain C++ header (`tests/gf16_reference_data.h`) so regular builds and CI never need Lean installed.

Reading order: `GF16.lean` (overview and axiom checks), `GF16/Poly.lean` (GF(2) polynomials as bit patterns), `GF16/Field.lean` (GF(2^16) mod `0x1100B` and field laws), `GF16/Reference.lean` (31-power multiply, input constants, and conditional repair), and `GF16/Generate.lean` (fast generator proven equal to `inputConstants`, reusing `refPowers` directly).

## What is proved

- **Multiplication and field structure** (`GF16.Poly`, `GF16.Field`):
  - For inputs `a < 0x10000` and `b < 0x10000`, shift-and-xor multiplication modulo `0x1100B` equals polynomial multiplication in `GF(2)[x] / (x^16 + x^12 + x^3 + x + 1)` (`shiftXorMul_eq_gfMul`).
  - `x^16 + x^12 + x^3 + x + 1` is irreducible over `GF(2)` via Rabin's test (`irreducible_poly`), so `GF16` is a field with multiplicative inverses (`GF16.exists_inv`, bundled in `gf16FieldLaws`).
- **Reference data** (`GF16.Reference`, `GF16.Generate`):
  - For inputs `a < 0x10000` and `b < 0x10000`, every product equals the XOR of `x^(i+j)` over set bits `i` of the factor `a` and `j` of the word `b` (`refMul_eq_gfMul`), and `i + j < 31` (`refMul_uses_only_31_powers`), so the 31 values `x^0 .. x^30` (`pow2_eq_gfPow`, `refPowers_lt`) determine every product.
  - `fastInputConstants_eq` proves equality of the generator's list values and order with `inputConstants`, and `inputConstants_take_11` pins the first 11 constants listed in the PAR 2.0 specification. Anything beyond the Lean definitions (such as compiling/running `generate_ref`, formatting, and emitting the header) is out of scope.
- **Input constants** (`GF16.Reference`):
  - `2` has multiplicative order `65535` (`two_order_65535`).
  - For exponents in `[0, 65535)`, there are `32768` powers of `2` whose exponent is not divisible by `3`, `5`, `17`, or `257` (`validExponents_length`, `inputConstants_length`), all distinct (`inputConstants_nodup`), and `2^e` has order `65535` if and only if `isValidExp e = true` (`order_65535_iff_isValidExp`, `inputConstants_order_65535`).
- **Conditional repair correctness** (`GF16.Reference`):
  - For any abstract matrices `E_used`, `E_missing`, and `R`, if `R * E_used = E_missing`, then `R(E_used x) = E_missing x` (`repair_correct`, where `x` holds one word per slice). When `E_missing` consists of identity rows selecting the missing slices, this restores every missing input word at every offset (`repair_restores_missing_blocks`). Anything beyond these theorems is out of scope.

## Build and verify

```sh
cd proofs/gf16
lake build
```

`GF16.lean` checks the exact axioms for every main specification theorem with `#guard_msgs`, so `lake build` fails if `sorryAx` or any unexpected axiom appears. Only subsets of `propext`, `Quot.sound`, and `Classical.choice` are allowed.

## Check reference data

`lake build generate_ref` alone skips `GF16.lean`'s axiom checks, so build both targets before comparing:

```sh
cd proofs/gf16
lake build GF16 generate_ref
.lake/build/bin/generate_ref > /tmp/gf16_reference_data.h
diff -u ../../tests/gf16_reference_data.h /tmp/gf16_reference_data.h
```
