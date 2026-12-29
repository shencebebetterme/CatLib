/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:48:21 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols

/-! # Sparse contractions for large multiplicity spaces

Most terms in a fixed matrix entry vanish. Testing for zero before
adding avoids projecting and combining every component of a tower of
integer pairs. The operation agrees with addition on all arguments,
so the same inverse and pentagon predicates can be used directly.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.IntegerSymbols
variable {R : Type} [AddZeroClass R] [DecidableEq R]

abbrev sparseAdd : Add R := ⟨fun x y => if y = 0 then x else if x = 0 then y else x + y⟩

theorem sparseAdd_eq : (sparseAdd : Add R) = (inferInstance : Add R) := by
  have h : (fun (x y : R) => if y = 0 then x else if x = 0 then y else x + y) = Add.add := by
    funext x y
    change _ = x + y
    split_ifs <;> simp_all
  unfold sparseAdd
  rw [h]

end CatLib.FusionMultiplicity.IntegerSymbols
