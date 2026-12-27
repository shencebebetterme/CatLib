/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.FusionCategory.FusionChannels.Duality
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # Cups and caps for self-dual fusion channels

For a self-dual label, the cap projects its square onto the unit channel. The
cup includes that channel with the reciprocal of the vacuum-to-vacuum entry of
the associator. Each triangle contracts a single recoupling coefficient.
-/

@[expose] public section

universe z
noncomputable section

open CatLib CatLib.FusionChannels
open CategoryTheory CategoryTheory.Limits

namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} {M : Type} {k : Type z} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Field k] (N : Rules I M)

/-- The two successive unit slots in a cup-cap contraction. -/
abbrev vacuum : Path I M := (N.unit, N.unitSlot, N.unitSlot)

/-- Include the unit channel in the square of the degree-`a` line with coefficient `s`. -/
def lineCup (a : I) (s : k) : N.tensorUnit k ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k a) :=
  hom fun d ↦ if h : d = N.unit then by
    subst d
    exact N.unitCoeff.smulRight (s • N.pure _ _ a a N.unit N.unitSlot (lineOne a) (lineOne a))
  else 0

@[simp] theorem lineCup_generator (a : I) (s : k) :
    component (N.lineCup a s) N.unit N.unitGenerator =
      s • N.pure _ _ a a N.unit N.unitSlot (lineOne a) (lineOne a) := by
  simp [lineCup]

/-- Project the square of the degree-`a` line onto its unit component. -/
def lineCap (a : I) : N.tensor (GradedVec.line k a) (GradedVec.line k a) ⟶ N.tensorUnit k :=
  hom fun d ↦ N.desc _ _ d fun i j _ ↦
    if hi : a = i then if hj : a = j then
      (LinearMap.proj ⟨hi⟩).smulRight
        ((LinearMap.proj ⟨hj⟩).smulRight (fun _ ↦ (1 : k)))
    else 0 else 0

@[simp] theorem lineCap_generator (a : I) (ha : N.allows a a N.unit N.unitSlot) :
    component (N.lineCap (k := k) a) N.unit
      (N.pure _ _ a a N.unit N.unitSlot (lineOne a) (lineOne a)) = N.unitGenerator := by
  simp [lineCap, ha]
  funext z
  change (1 : k) * (1 * 1) = 1
  simp

/-- A non-unit output contributes zero to a contraction. -/
theorem lineCap_off (a d : I) (hd : d ≠ N.unit)
    (w : Fiber (N.tensor (GradedVec.line k a) (GradedVec.line k a)) d) :
    component (N.lineCap a) d w = 0 :=
  @Subsingleton.elim _ (GradedVec.line_off k hd.symm) _ _

variable {N} (A : N.Recoupling k)

/-- Contracting the right pair after creating the left pair returns the original line. -/
theorem line_left_zigzag (a : I) (ha : N.allows a a N.unit N.unitSlot)
    (uniqueVac : ∀ i, N.allows a a N.unit i = decide (i = N.unitSlot))
    (hF : A.F a a a a N.vacuum N.vacuum ≠ 0) :
    let L := GradedVec.line k a
    (N.leftUnitor L).inv ≫ N.tensorHom (N.lineCup a (A.F a a a a N.vacuum N.vacuum)⁻¹) (𝟙 L) ≫
      assocHom A L L L ≫ N.tensorHom (𝟙 L) (N.lineCap a) ≫ (N.rightUnitor L).hom = 𝟙 L := by
  dsimp only
  apply from_line_ext
  simp only [component_comp, leftUnitor_inv_apply, tensorHom_pure, lineCup_generator, component_id,
    map_smul, LinearMap.smul_apply, assocHom_pure, map_sum]
  rw [Finset.sum_eq_single N.vacuum]
  · simp [rightUnitor, ha, smul_smul, hF]
  · rintro ⟨d,i,j⟩ _ hd
    by_cases h : d = N.unit
    · subst d
      have hz : A.F a a a a N.vacuum (N.unit,i,j) = 0 := by
        by_contra hn
        have hv := (A.supportF a a a a _ _ hn).2
        simp [rightValid, uniqueVac, N.unit_right] at hv
        exact hd (by simp [vacuum, hv.1, hv.2])
      simp [hz]
    · simp [N.lineCap_off a d h]
  · simp

/-- Contracting the left pair after creating the right pair gives the other zigzag. -/
theorem line_right_zigzag (a : I) (ha : N.allows a a N.unit N.unitSlot)
    (uniqueVac : ∀ i, N.allows a a N.unit i = decide (i = N.unitSlot))
    (hF : A.F a a a a N.vacuum N.vacuum ≠ 0)
    (hG : A.G a a a a N.vacuum N.vacuum = A.F a a a a N.vacuum N.vacuum) :
    let L := GradedVec.line k a
    (N.rightUnitor L).inv ≫ N.tensorHom (𝟙 L) (N.lineCup a (A.F a a a a N.vacuum N.vacuum)⁻¹) ≫
      assocInv A L L L ≫ N.tensorHom (N.lineCap a) (𝟙 L) ≫ (N.leftUnitor L).hom = 𝟙 L := by
  dsimp only
  apply from_line_ext
  simp only [component_comp, rightUnitor_inv_apply, tensorHom_pure, lineCup_generator, component_id,
    map_smul, assocInv_pure, map_sum]
  rw [Finset.sum_eq_single N.vacuum]
  · simp [leftUnitor, ha, smul_smul, hG, hF]
  · rintro ⟨d,i,j⟩ _ hd
    by_cases h : d = N.unit
    · subst d
      have hz : A.G a a a a (N.unit,i,j) N.vacuum = 0 := by
        by_contra hn
        have hv := (A.supportG a a a a _ _ hn).1
        simp [leftValid, uniqueVac, N.unit_left] at hv
        exact hd (by simp [vacuum, hv.1, hv.2])
      simp [hz]
    · simp [N.lineCap_off a d h]
  · simp

namespace Recoupling

open MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The cap and the normalized cup exhibit the degree-`a` line as its own dual. -/
@[instance_reducible] def linePairing (a : I) (ha : N.allows a a N.unit N.unitSlot)
    (uniqueVac : ∀ i, N.allows a a N.unit i = decide (i = N.unitSlot))
    (hF : A.F a a a a N.vacuum N.vacuum ≠ 0)
    (hG : A.G a a a a N.vacuum N.vacuum = A.F a a a a N.vacuum N.vacuum) :
    ExactPairing (C := A.Space) (GradedVec.line k a) (GradedVec.line k a) where
  coevaluation' := N.lineCup a (A.F a a a a N.vacuum N.vacuum)⁻¹
  evaluation' := N.lineCap a
  coevaluation_evaluation' := by
    let L : A.Space := GradedVec.line k a
    change _ = (ρ_ L).hom ≫ (λ_ L).inv
    apply (cancel_epi (ρ_ L).inv).1
    apply (cancel_mono (λ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    exact
      line_right_zigzag A a ha uniqueVac hF hG
  evaluation_coevaluation' := by
    let L : A.Space := GradedVec.line k a
    change _ = (λ_ L).hom ≫ (ρ_ L).inv
    apply (cancel_epi (λ_ L).inv).1
    apply (cancel_mono (ρ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    exact
      line_left_zigzag A a ha uniqueVac hF

/-- A homogeneous basis extends the self-duality of the simple lines to all objects. -/
@[instance_reducible] def rigid (uniqueVac : ∀ a i, N.allows a a N.unit i = decide (i = N.unitSlot))
    (nonzero : ∀ a, A.F a a a a N.vacuum N.vacuum ≠ 0)
    (vacEq : ∀ a, A.G a a a a N.vacuum N.vacuum = A.F a a a a N.vacuum N.vacuum) : RigidCategory A.Space where
  rightDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : A.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasRightDual (C := A.Space) (L i) :=
      { rightDual := L i, exact := A.linePairing _ (by simp [uniqueVac]) (uniqueVac _) (nonzero _) (vacEq _) }
    exact hasRightDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)
  leftDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : A.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasLeftDual (C := A.Space) (L i) :=
      { leftDual := L i, exact := A.linePairing _ (by simp [uniqueVac]) (uniqueVac _) (nonzero _) (vacEq _) }
    exact hasLeftDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)

end Recoupling

end CatLib.FusionMultiplicity.Rules
