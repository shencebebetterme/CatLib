/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Category
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # Cups and caps for self-dual fusion channels

For a self-dual label, the cap projects its square onto the unit channel. The
cup includes that channel with the reciprocal of the vacuum-to-vacuum entry of
the associator. Each triangle contracts a single recoupling coefficient.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CatLib.FusionChannels

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- The basis vector of the homogeneous line in degree `a`. -/
def lineOne (a : I) : Fiber (GradedVec.line k a) a := fun _ ↦ 1

omit [Fintype I] in
/-- A map from a homogeneous line is determined by the image of its basis vector. -/
theorem from_line_ext {a : I} {X : GradedVec k I} {f g : GradedVec.line k a ⟶ X}
    (h : component f a (lineOne a) = component g a (lineOne a)) : f = g := by
  apply hom_ext
  intro d
  apply LinearMap.ext
  intro v
  by_cases ha : a = d
  · subst d
    have hv : v = v ⟨rfl⟩ • lineOne (k := k) a := by
      funext z
      exact (mul_one _).symm
    rw [hv, map_smul, map_smul, h]
  · have hv : v = 0 := @Subsingleton.elim _ (GradedVec.line_off k ha) _ _
    simp [hv]

/-- Include the unit channel in the square of the degree-`a` line with coefficient `s`. -/
def lineCup (a : I) (s : k) : N.tensorUnit k ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k a) :=
  hom fun d ↦ if h : d = N.unit then by
    subst d
    exact N.unitCoeff.smulRight (s • N.pure _ _ a a N.unit (lineOne a) (lineOne a))
  else 0

@[simp] theorem lineCup_generator (a : I) (s : k) :
    component (N.lineCup a s) N.unit N.unitGenerator =
      s • N.pure _ _ a a N.unit (lineOne a) (lineOne a) := by
  simp [lineCup]

/-- Project the square of the degree-`a` line onto its unit component. -/
def lineCap (a : I) : N.tensor (GradedVec.line k a) (GradedVec.line k a) ⟶ N.tensorUnit k :=
  hom fun d ↦ N.desc _ _ d fun i j ↦
    if hi : a = i then if hj : a = j then
      (LinearMap.proj ⟨hi⟩).smulRight
        ((LinearMap.proj ⟨hj⟩).smulRight (fun _ ↦ (1 : k)))
    else 0 else 0

@[simp] theorem lineCap_generator (a : I) (ha : N.allows a a N.unit) :
    component (N.lineCap (k := k) a) N.unit
      (N.pure _ _ a a N.unit (lineOne a) (lineOne a)) = N.unitGenerator := by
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
theorem line_left_zigzag (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) :
    let L := GradedVec.line k a
    (N.leftUnitor L).inv ≫ N.tensorHom (N.lineCup a (A.F a a a a N.unit N.unit)⁻¹) (𝟙 L) ≫
      assocHom A L L L ≫ N.tensorHom (𝟙 L) (N.lineCap a) ≫ (N.rightUnitor L).hom = 𝟙 L := by
  dsimp only
  apply from_line_ext
  simp only [component_comp, leftUnitor_inv_apply, tensorHom_pure, lineCup_generator, component_id,
    map_smul, LinearMap.smul_apply, assocHom_pure, map_sum]
  rw [Finset.sum_eq_single N.unit]
  · simp [rightUnitor, ha, smul_smul, hF]
  · intro d _ hd
    simp [N.lineCap_off a d hd]
  · simp

/-- Contracting the left pair after creating the right pair gives the other zigzag. -/
theorem line_right_zigzag (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) :
    let L := GradedVec.line k a
    (N.rightUnitor L).inv ≫ N.tensorHom (𝟙 L) (N.lineCup a (A.F a a a a N.unit N.unit)⁻¹) ≫
      assocInv A L L L ≫ N.tensorHom (N.lineCap a) (𝟙 L) ≫ (N.leftUnitor L).hom = 𝟙 L := by
  dsimp only
  apply from_line_ext
  simp only [component_comp, rightUnitor_inv_apply, tensorHom_pure, lineCup_generator, component_id,
    map_smul, assocInv_pure, map_sum]
  rw [Finset.sum_eq_single N.unit]
  · simp [leftUnitor, ha, smul_smul, hF]
  · intro d _ hd
    simp [N.lineCap_off a d hd]
  · simp

namespace Recoupling

open MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The cap and the normalized cup exhibit the degree-`a` line as its own dual. -/
@[instance_reducible] def linePairing (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) :
    ExactPairing (C := A.Space) (GradedVec.line k a) (GradedVec.line k a) where
  coevaluation' := N.lineCup a (A.F a a a a N.unit N.unit)⁻¹
  evaluation' := N.lineCap a
  coevaluation_evaluation' := by
    let L : A.Space := GradedVec.line k a
    change _ = (ρ_ L).hom ≫ (λ_ L).inv
    apply (cancel_epi (ρ_ L).inv).1
    apply (cancel_mono (λ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    exact
      line_right_zigzag A a ha hF
  evaluation_coevaluation' := by
    let L : A.Space := GradedVec.line k a
    change _ = (λ_ L).hom ≫ (ρ_ L).inv
    apply (cancel_epi (λ_ L).inv).1
    apply (cancel_mono (ρ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    exact
      line_left_zigzag A a ha hF

/-- A homogeneous basis extends the self-duality of the simple lines to all objects. -/
@[instance_reducible] def rigid (selfDual : ∀ a, N.allows a a N.unit)
    (nonzero : ∀ a, A.F a a a a N.unit N.unit ≠ 0) : RigidCategory A.Space where
  rightDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : A.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasRightDual (C := A.Space) (L i) :=
      { rightDual := L i, exact := A.linePairing _ (selfDual _) (nonzero _) }
    exact hasRightDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)
  leftDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : A.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasLeftDual (C := A.Space) (L i) :=
      { leftDual := L i, exact := A.linePairing _ (selfDual _) (nonzero _) }
    exact hasLeftDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)

end Recoupling

end CatLib.FusionChannels
