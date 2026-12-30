import Lake
open Lake DSL

-- Lake is Lean's build tool. Require every name to be declared so a
-- misspelled variable cannot silently become a new input to a theorem.
package gf16 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

-- Running lake build checks GF16.lean and all four files it imports.
@[default_target]
lean_lib GF16 where
  roots := #[`GF16]

-- Running lake build generate_ref also builds the program that prints
-- the C++ header. Building it alone does not overwrite the checked-in file.
lean_exe generate_ref where
  root := `GF16.Generate
