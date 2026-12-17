/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:44:30 +08:00
-/
import CatLib.TensorCategory.Distinguished.Radford

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.Radford

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteTensorCategory k C]

-- The conjugating factors need not be units individually isomorphic to the tensor unit.
example {D : C} (h : IsDistinguishedObject D) (V : C) :
    (doubleDual C).obj V ≅ ((Dᘁ : C) ⊗ (doubleLeftDual C).obj V) ⊗ D :=
  (isomorphism k h).app V

example : ∃ n : ℕ, 0 < n ∧ Nonempty (power (doubleLeftDual C) n ≅ power (doubleDual C) n) := by
  obtain ⟨n, hn, i, _⟩ := exists_power_iso k C
  exact ⟨n, hn, ⟨i⟩⟩

example (h : IsUnimodularCategory C) : doubleLeftDual C ≅ doubleDual C :=
  unimodularIso k h

#print axioms Radford.isomorphism
#print axioms Radford.isomorphism_tensor
#print axioms Radford.exists_power_iso
#print axioms Radford.unimodularIso_tensor
