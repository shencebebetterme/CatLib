/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:25:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.PrescribedEvaluation
public import CatLib.FusionCategory.FusionMultiplicity.VacuumContraction
public import CatLib.FusionCategory.FusionMultiplicity.VacuumTrace
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # Vacuum coefficients forced by rigidity

For a label `a` and a dual label `b`, evaluate the two snake composites
on their homogeneous lines, with both cup and cap of coefficient one.
The entries of the forward and inverse associators are therefore equal
and invertible in a rigid recoupling category. This supplies the converse
to `exactPairingOfVacuum` used in specialization.
-/

@[expose] public section
noncomputable section
universe z
open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib.FusionChannels

namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} {M : Type} {k : Type z} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Field k]
    {N : Rules I M} {a b : I}

/-- If the unit slot is present, its inclusion and projection satisfy `cup ≫ cap = 𝟙 _`. -/
theorem pairCup_pairCap (h : N.allows a b N.unit N.unitSlot) :
    N.pairCup a b (1 : k) ≫ N.pairCap a b = 𝟙 _ := by
  simpa using N.pairCup_comp_pairCap a b (1 : k) h

namespace Recoupling
variable (R : N.Recoupling k)

/-- The snake on `L a` with unscaled cup has coefficient `F(a,b,a;a)[1,1]`. -/
theorem forward_vacuum (uniqueVac : ∀ i, N.allows b a N.unit i = decide (i = N.unitSlot)) :
    let X : R.Space := GradedVec.line k a
    let Y : R.Space := GradedVec.line k b
    let u : 𝟙_ R.Space ⟶ X ⊗ Y := N.pairCup a b (1 : k)
    let v : Y ⊗ X ⟶ 𝟙_ R.Space := N.pairCap b a
    (λ_ X).inv ≫ u ▷ X ≫ (α_ X Y X).hom ≫ X ◁ v ≫ (ρ_ X).hom =
      R.F a b a a N.vacuum N.vacuum • 𝟙 X := by
  change (N.leftUnitor _).inv ≫ N.tensorHom (N.pairCup a b (1 : k)) (𝟙 _) ≫
    assocHom R _ _ _ ≫ N.tensorHom (𝟙 _) (N.pairCap b a) ≫ (N.rightUnitor _).hom =
      R.F a b a a N.vacuum N.vacuum • 𝟙 (GradedVec.line k a)
  apply from_line_ext
  simp only [component_comp, leftUnitor_inv_apply, tensorHom_pure, pairCup_generator,
    component_smul_apply, component_id, one_smul, assocHom_pure, map_sum]
  rw [Finset.sum_eq_single N.vacuum]
  · have hba : N.allows b a N.unit N.unitSlot := by simp [uniqueVac]
    simp [rightUnitor, hba]
  · rintro ⟨d,i,j⟩ _ hd
    by_cases h : d = N.unit
    · subst d
      have hz : R.F a b a a N.vacuum (N.unit,i,j) = 0 := by
        by_contra hn
        have hv := (R.supportF a b a a _ _ hn).2
        simp [rightValid, uniqueVac, N.unit_right] at hv
        exact hd (by simp [vacuum, hv.1, hv.2])
      simp [hz]
    · simp [N.pairCap_off b a d h]
  · simp

/-- The snake on `L b` with unscaled cup has coefficient `G(b,a,b;b)[1,1]`. -/
theorem inverse_vacuum (uniqueVac : ∀ i, N.allows b a N.unit i = decide (i = N.unitSlot)) :
    let X : R.Space := GradedVec.line k a
    let Y : R.Space := GradedVec.line k b
    let u : 𝟙_ R.Space ⟶ X ⊗ Y := N.pairCup a b (1 : k)
    let v : Y ⊗ X ⟶ 𝟙_ R.Space := N.pairCap b a
    (ρ_ Y).inv ≫ Y ◁ u ≫ (α_ Y X Y).inv ≫ v ▷ Y ≫ (λ_ Y).hom =
      R.G b a b b N.vacuum N.vacuum • 𝟙 Y := by
  change (N.rightUnitor _).inv ≫ N.tensorHom (𝟙 _) (N.pairCup a b (1 : k)) ≫
    assocInv R _ _ _ ≫ N.tensorHom (N.pairCap b a) (𝟙 _) ≫ (N.leftUnitor _).hom =
      R.G b a b b N.vacuum N.vacuum • 𝟙 (GradedVec.line k b)
  apply from_line_ext
  simp only [component_comp, rightUnitor_inv_apply, tensorHom_pure, pairCup_generator,
    component_smul_apply, component_id, one_smul, assocInv_pure, map_sum]
  rw [Finset.sum_eq_single N.vacuum]
  · have hba : N.allows b a N.unit N.unitSlot := by simp [uniqueVac]
    simp [leftUnitor, hba]
  · rintro ⟨d,i,j⟩ _ hd
    by_cases h : d = N.unit
    · subst d
      have hz : R.G b a b b (N.unit,i,j) N.vacuum = 0 := by
        by_contra hn
        have hv := (R.supportG b a b b _ _ hn).1
        simp [leftValid, uniqueVac, N.unit_left] at hv
        exact hd (by simp [vacuum, hv.1, hv.2])
      simp [hz]
    · simp [N.pairCap_off b a d h]
  · simp

/-- In a rigid category the two vacuum coefficients coincide and are units.
Here `a ⊗ b` contains the unit and `b ⊗ a` contains it exactly once. -/
theorem vacuum_of_rigid [RigidCategory R.Space] (hab : N.allows a b N.unit N.unitSlot)
    (uniqueVac : ∀ i, N.allows b a N.unit i = decide (i = N.unitSlot)) :
    IsUnit (R.F a b a a N.vacuum N.vacuum) ∧
      R.G b a b b N.vacuum N.vacuum = R.F a b a a N.vacuum N.vacuum := by
  let X : R.Space := GradedVec.line k a
  let Y : R.Space := GradedVec.line k b
  let u : 𝟙_ R.Space ⟶ X ⊗ Y := N.pairCup a b (1 : k)
  let v : Y ⊗ X ⟶ 𝟙_ R.Space := N.pairCap b a
  let sx : Simple X := GradedVec.simple_line k a
  let sy : Simple Y := GradedVec.simple_line k b
  let sd := simple_rightDual_of_simple k X
  have nz := id_nonzero (N.tensorUnit k)
  have hu : u ≠ 0 := fun h =>
    nz (by rw [← pairCup_pairCap hab, show N.pairCup a b (1 : k) = 0 from h, zero_comp])
  have hba : N.allows b a N.unit N.unitSlot := by simp [uniqueVac]
  have hv : v ≠ 0 := fun h =>
    nz (by rw [← pairCup_pairCap hba, show N.pairCap (k := k) b a = 0 from h, comp_zero])
  have dim : Module.finrank k (X ⟶ X) = 1 := by
    let e := AlgEquiv.ofBijective (Algebra.ofId k (End X)) (GradedVec.line_scalars k a)
    rw [← (End.linearEquiv (R := k) (X := X)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
      Module.finrank_self]
  obtain ⟨c, p, cu, cv⟩ := exists_normalized_pairing k dim hu hv
  have f : c * R.F a b a a N.vacuum N.vacuum = 1 := by
    apply smul_left_injective k (id_nonzero X)
    dsimp only
    have eq := congrArg (fun t => (λ_ X).inv ≫ t ≫ (ρ_ X).hom) p.evaluation_coevaluation'
    rw [mul_smul, one_smul, ← R.forward_vacuum uniqueVac]
    simpa only [cu, cv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc] using eq
  have g : c * R.G b a b b N.vacuum N.vacuum = 1 := by
    apply smul_left_injective k (id_nonzero Y)
    dsimp only
    have eq := congrArg (fun t => (ρ_ Y).inv ≫ t ≫ (λ_ Y).hom) p.coevaluation_evaluation'
    rw [mul_smul, one_smul, ← R.inverse_vacuum uniqueVac]
    simpa only [cu, cv, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc] using eq
  exact ⟨IsUnit.of_mul_eq_one _ ((mul_comm _ c).trans f),
    mul_left_cancel₀ (IsUnit.of_mul_eq_one _ f).ne_zero (g.trans f.symm)⟩

/-- An involution `d` with one vacuum slot for each pair `(d a,a)` gives a rigid
form of the original associator, with unchanged multiplicity spaces. -/
def rigidForm [RigidCategory R.Space] (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) : N.RigidForm k :=
  R.rigidFormOfUnit d hd hv fun a =>
    (R.vacuum_of_rigid (by simpa [hd a] using hv (d a) N.unitSlot) (hv a)).1

/-- For a fixed duality on labels with a single vacuum channel, the
forward vacuum entries alone detect rigidity of the graded category. -/
theorem nonempty_rigid_iff_vacuum_unit (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) :
    Nonempty (RigidCategory R.Space) ↔
      ∀ a, IsUnit (R.F a (d a) a a N.vacuum N.vacuum) := by
  constructor
  · rintro ⟨r⟩
    exact (R.rigidForm d hd hv).invertible
  · exact fun h => ⟨(R.rigidFormOfUnit d hd hv h).rigid⟩

end Recoupling
end CatLib.FusionMultiplicity.Rules
