/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:22:25 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Duality

/-! # Dual pairs of distinct lines in a recoupling category

The two snake identities contract different recoupling matrices, on the
alternating triples `(a,b,a)` and `(b,a,b)`. A common nonzero vacuum entry
normalizes the cup, even when the simple lines are not self-dual.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CatLib.FusionChannels

namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} {M : Type} {k : Type z} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Field k]
    (N : Rules I M)

/-- Include the distinguished vacuum slot in `L a ⊗ L b` with coefficient `s`. -/
def pairCup (a b : I) (s : k) : N.tensorUnit k ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b) :=
  hom fun d => if h : d = N.unit then by
    subst d
    exact N.unitCoeff.smulRight (s • N.pure _ _ a b N.unit N.unitSlot (lineOne a) (lineOne b))
  else 0

@[simp] theorem pairCup_generator (a b : I) (s : k) :
    component (N.pairCup a b s) N.unit N.unitGenerator =
      s • N.pure _ _ a b N.unit N.unitSlot (lineOne a) (lineOne b) := by
  simp [pairCup]

/-- Contract `L a ⊗ L b` to the tensor unit by evaluating the two line coordinates. -/
def pairCap (a b : I) : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ N.tensorUnit k :=
  hom fun d => N.desc _ _ d fun i j _ =>
    if hi : a = i then if hj : b = j then
      (LinearMap.proj ⟨hi⟩).smulRight ((LinearMap.proj ⟨hj⟩).smulRight (fun _ => (1 : k)))
    else 0 else 0

@[simp] theorem pairCap_generator (a b : I) (h : N.allows a b N.unit N.unitSlot) :
    component (N.pairCap (k := k) a b) N.unit
      (N.pure _ _ a b N.unit N.unitSlot (lineOne a) (lineOne b)) = N.unitGenerator := by
  simp [pairCap, h]
  funext i
  change (1 : k) * (1 * 1) = 1
  simp

theorem pairCap_off (a b d : I) (hd : d ≠ N.unit)
    (w : Fiber (N.tensor (GradedVec.line k a) (GradedVec.line k b)) d) :
    component (N.pairCap a b) d w = 0 :=
  @Subsingleton.elim _ (GradedVec.line_off k hd.symm) _ _

namespace Recoupling

variable {N} (R : N.Recoupling k)

/-- A common nonzero vacuum coefficient of `F a b a a` and `G b a b b`
exhibits `L b` as a right dual of `L a`. The cap uses the unique vacuum
slot in `L b ⊗ L a`, and the cup has the reciprocal coefficient. -/
@[instance_reducible] def exactPairingOfVacuum (a b : I)
    (uniqueVac : ∀ i, N.allows b a N.unit i = decide (i = N.unitSlot))
    (nonzero : R.F a b a a N.vacuum N.vacuum ≠ 0)
    (inverse : R.G b a b b N.vacuum N.vacuum = R.F a b a a N.vacuum N.vacuum) :
    ExactPairing (C := R.Space) (GradedVec.line k a) (GradedVec.line k b) where
  coevaluation' := N.pairCup a b (R.F a b a a N.vacuum N.vacuum)⁻¹
  evaluation' := N.pairCap b a
  coevaluation_evaluation' := by
    let L : R.Space := GradedVec.line k b
    change _ = (ρ_ L).hom ≫ (λ_ L).inv
    apply (cancel_epi (ρ_ L).inv).1
    apply (cancel_mono (λ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    change (N.rightUnitor _).inv ≫ N.tensorHom (𝟙 _)
      (N.pairCup a b (R.F a b a a N.vacuum N.vacuum)⁻¹) ≫
      assocInv R _ _ _ ≫ N.tensorHom (N.pairCap b a) (𝟙 _) ≫ (N.leftUnitor _).hom = 𝟙 _
    apply from_line_ext
    simp only [component_comp, rightUnitor_inv_apply, tensorHom_pure, pairCup_generator,
      component_id, map_smul, assocInv_pure, map_sum]
    rw [Finset.sum_eq_single N.vacuum]
    · have hba : N.allows b a N.unit N.unitSlot := by simp [uniqueVac]
      simp [leftUnitor, hba, smul_smul, inverse, nonzero]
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
  evaluation_coevaluation' := by
    let L : R.Space := GradedVec.line k a
    change _ = (λ_ L).hom ≫ (ρ_ L).inv
    apply (cancel_epi (λ_ L).inv).1
    apply (cancel_mono (ρ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    change (N.leftUnitor _).inv ≫ N.tensorHom
      (N.pairCup a b (R.F a b a a N.vacuum N.vacuum)⁻¹) (𝟙 _) ≫
      assocHom R _ _ _ ≫ N.tensorHom (𝟙 _) (N.pairCap b a) ≫ (N.rightUnitor _).hom = 𝟙 _
    apply from_line_ext
    simp only [component_comp, leftUnitor_inv_apply, tensorHom_pure, pairCup_generator,
      component_id, map_smul, LinearMap.smul_apply, assocHom_pure, map_sum]
    rw [Finset.sum_eq_single N.vacuum]
    · have hba : N.allows b a N.unit N.unitSlot := by simp [uniqueVac]
      simp [rightUnitor, hba, smul_smul, nonzero]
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

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Extend the pairings `ExactPairing (L a) (L (d a))` of an involutive label duality to
all finite graded spaces by taking biproducts of their homogeneous lines. -/
@[instance_reducible] def rigidOfDualLabels (d : I → I) (invol : Function.Involutive d)
    (pair : ∀ a, ExactPairing (C := R.Space) (GradedVec.line k a) (GradedVec.line k (d a))) :
    RigidCategory R.Space where
  rightDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : R.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasRightDual (C := R.Space) (L i) :=
      { rightDual := GradedVec.line k (d (e i).1), exact := pair _ }
    exact hasRightDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)
  leftDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : R.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasLeftDual (C := R.Space) (L i) :=
      { leftDual := GradedVec.line k (d (e i).1)
        exact := by simpa only [invol (e i).1] using pair (d (e i).1) }
    exact hasLeftDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)

end Recoupling
end CatLib.FusionMultiplicity.Rules
