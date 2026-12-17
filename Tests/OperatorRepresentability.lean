/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:14:12 +08:00
-/
import CatLib.CategoryTheory.Monoidal.OperatorRepresentability
import CatLib.FusionCategory.Symmetric.OperatorBound

/-! A universal element can be verified on `Irr(C)`. -/

open CategoryTheory CatLib
noncomputable section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem ℂ W} (χ : S.Character)

example {A : C} (u : OperatorFamily W A) (hu : u ∈ S.space A)
    (surj : ∀ (i : SimpleClass C) (a : OperatorFamily W i.rep), a ∈ S.space i.rep →
      ∃ f : i.rep ⟶ A, χ.Equivalent a (u.pre f))
    (inj : ∀ (i : SimpleClass C) {f g : i.rep ⟶ A}, χ.Equivalent (u.pre f) (u.pre g) → f = g) :
    χ.IsUniversal u :=
  χ.isUniversal_of_simples (IsMultifusionCategory.semisimple (k := ℂ)) u hu surj inj

#print axioms CatLib.OperatorSystem.Character.Equivalent.of_resolution
#print axioms CatLib.OperatorSystem.Character.equivalent_of_summands
#print axioms CatLib.OperatorSystem.Character.isUniversal_of_simples
