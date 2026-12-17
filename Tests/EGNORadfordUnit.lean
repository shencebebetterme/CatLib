/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:53:13 +08:00
-/
import CatLib.TensorCategory.Distinguished.RadfordUnitComparison

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.Radford

noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteTensorCategory k C] {D : C}

/-- Install the supplied structures and verify the actual Mathlib predicate. -/
example (hD : IsDistinguishedObject D) :
    let t := isomorphismMonoidal k hD
    letI := t.source
    letI := t.target
    (isomorphism k hD).hom.IsMonoidal :=
  (isomorphismMonoidal k hD).monoidal

/-- One witness satisfies the tensor square and the unit square. -/
example : ∃ n : ℕ, 0 < n ∧ ∃ i : power (doubleLeftDual C) n ≅ power (doubleDual C) n,
    (∀ X Y, (powerTensor (leftTensorator C) n X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (powerTensor (rightTensorator C) n X Y).hom) ∧
    (powerUnit (leftTensorator C) leftUnitWitness n).hom ≫ i.hom.app (𝟙_ C) =
      (powerUnit (rightTensorator C) FusionCenter.doubleDualUnit n).hom := by
  obtain ⟨n, hn, i, ⟨c⟩, hu⟩ := exists_power_monoidal k C
  refine ⟨n, hn, i, fun X Y => ?_, hu⟩
  let := c.source
  let := c.target
  rw [← c.source_μ, ← c.target_μ]
  exact c.monoidal.tensor X Y

#print axioms CatLib.Radford.tensorUnitIso
#print axioms CatLib.Radford.tensorUnitIso_natural
#print axioms CatLib.Radford.tensorUnitIso_eq_monoidal
#print axioms CatLib.Radford.right_unit_eq
#print axioms CatLib.Radford.Crossing.conjugationMonoidal
#print axioms CatLib.Radford.isomorphismMonoidal
#print axioms CatLib.Radford.isomorphism_unit
#print axioms CatLib.Radford.exists_power_monoidal
#print axioms CatLib.Radford.unimodularIsoMonoidal
