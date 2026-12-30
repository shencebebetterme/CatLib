/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:56:36 +08:00
-/
module

public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms
public import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Detecting simple objects by adjunction

The target of the left adjoint may be any preadditive category with
kernels. The criterion for a nontrivial Hom set only needs the ordinary
adjunction. The multiplicity calculation needs linearity.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {R : D ⥤ C}
    [Preadditive D] [HasKernels D] {X : C} {Y Z : D}

/-- Nontriviality of the Hom set detects equality of two simple classes. -/
theorem nontrivial_hom_simple_iff [Simple Z] [Simple Y] :
    Nontrivial (Z ⟶ Y) ↔ Nonempty (Z ≅ Y) := by
  rw [nontrivial_iff_exists_ne 0]
  constructor
  · rintro ⟨f,hf⟩
    let := isIso_of_hom_simple hf
    exact ⟨asIso f⟩
  · rintro ⟨e⟩
    exact ⟨e.hom,(isIso_iff_nonzero e.hom).mp inferInstance⟩

theorem nontrivial_hom_rightAdjoint_iff (a : F ⊣ R) [Simple (F.obj X)] [Simple Y] :
    Nontrivial (X ⟶ R.obj Y) ↔ Nonempty (F.obj X ≅ Y) :=
  (a.homEquiv X Y).symm.nontrivial_congr.trans nontrivial_hom_simple_iff

/-- Dimension of the Hom space into a right adjoint when both relevant
objects are simple and the test object has scalar endomorphisms. -/
theorem LinearAdjunction.finrank_hom_simple (k : Type*) [Field k]
    [Preadditive C] [Linear k C] [Linear k D] [F.Additive] [F.Linear k]
    (a : F ⊣ R) [Simple (F.obj X)] [Simple Y] [s : HasScalarEnd k Y] :
    Module.finrank k (X ⟶ R.obj Y) = if Nonempty (F.obj X ≅ Y) then 1 else 0 := by
  rw [(homEquiv k a X Y).finrank_eq]
  split
  · next h =>
    obtain ⟨e⟩ := h
    let r := AlgEquiv.ofBijective (Algebra.ofId k (End Y)) s.bijective_algebraMap
    rw [(Linear.homCongr k e (Iso.refl Y)).finrank_eq,
      ← (End.linearEquiv (X := Y) (R := k)).finrank_eq,
      ← r.toLinearEquiv.finrank_eq, Module.finrank_self]
  · next h =>
    exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => h ⟨e⟩

end CatLib
