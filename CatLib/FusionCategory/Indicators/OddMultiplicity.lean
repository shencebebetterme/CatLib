/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:35:24 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Frobenius–Schur signs of summands of odd multiplicity

A nondegenerate symmetric form would give a nondegenerate alternating form on
the multiplicity space of a simple with negative sign. Thus any self-dual
simple of odd multiplicity has positive sign. This applies to tensor squares
of self-dual simples, independently of the sign of the original simple.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory Semisimple
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

/-- An alternating pairing on an odd-dimensional complex space has nonzero radical. -/
theorem not_skew_of_odd {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (B : LinearMap.BilinForm ℂ V)
    (nondeg : B.SeparatingLeft) (skew : ∀ f g, B f g = - B g f)
    (odd : Odd (Module.finrank ℂ V)) : False := by
  let b := Module.finBasis ℂ V
  let M := LinearMap.BilinForm.toMatrix b B
  have nd : B.Nondegenerate := ⟨nondeg, fun g hg =>
    nondeg g fun f => by rw [skew, hg, neg_zero]⟩
  have hn : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp nd
  have ht : Mᵀ = - M := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M, LinearMap.BilinForm.toMatrix_apply]
    exact skew _ _
  have h := M.det_transpose
  rw [ht, Matrix.det_neg, Fintype.card_fin, odd.neg_one_pow, neg_one_mul] at h
  exact hn (by linear_combination -h / 2)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- An odd-multiplicity self-dual simple in an object with a symmetric
nondegenerate form has positive second indicator. -/
theorem secondIndicator_of_odd_multiplicity (p : PivotalStructure C) {X Y : C}
    (u : X ≅ Xᘁ) (symm : pivotalTranspose p X u.hom = u.hom)
    [Simple Y] (e : Y ≅ Yᘁ) (odd : Odd (Module.finrank ℂ (Y ⟶ X))) :
    secondIndicator p Y = 1 := by
  obtain ⟨c,hc,ht⟩ := selfDualSimple_indicator_sign p Y e
  rcases hc with hc | hc
  · have dim : Module.finrank ℂ (Y ⟶ (Yᘁ : C)) = 1 :=
      (Linear.homCongr ℂ (Iso.refl Y) e.symm).finrank_eq.trans
        (finrank_endomorphism_simple_eq_one ℂ Y)
    have h : pivotalTranspose p Y = c • LinearMap.id := LinearMap.ext ht
    simp [secondIndicator, h, hc, LinearMap.trace_id, dim]
  let L : (Y ⟶ X) →ₗ[ℂ] (X ⟶ Y) :=
    { toFun := fun f => u.hom ≫ fᘁ ≫ e.inv
      map_add' := by intros; simp [rightAdjointMate]
      map_smul' := by intros; simp [rightAdjointMate] }
  let B : LinearMap.BilinForm ℂ (Y ⟶ X) := (simplePairingEquiv ℂ Y X).toLinearMap.comp L
  have nd : B.SeparatingLeft := by
    intro f h
    have hL : L f = 0 := (simplePairingEquiv ℂ Y X).injective
      ((LinearMap.ext h : B f = 0).trans (map_zero _).symm)
    have hf : fᘁ = 0 := by
      apply (cancel_epi u.hom).mp
      apply (cancel_mono e.inv).mp
      simpa [L] using hL
    have eq := p.iso.hom.naturality f
    change f ≫ p.iso.hom.app X = p.iso.hom.app Y ≫ (fᘁ)ᘁ at eq
    rw [hf] at eq
    exact (cancel_mono (p.iso.hom.app X)).mp (by simpa [rightAdjointMate] using eq)
  apply False.elim (not_skew_of_odd B nd ?_ odd)
  intro f g
  have eq := ht (f ≫ u.hom ≫ gᘁ)
  rw [hc, neg_smul, one_smul] at eq
  change p.iso.hom.app Y ≫ (f ≫ u.hom ≫ gᘁ)ᘁ = _ at eq
  change p.iso.hom.app X ≫ u.homᘁ = u.hom at symm
  have hg := (p.iso.hom.naturality g).symm
  change p.iso.hom.app Y ≫ (gᘁ)ᘁ = g ≫ p.iso.hom.app X at hg
  simp only [comp_rightAdjointMate, Category.assoc] at eq
  rw [← Category.assoc, hg, Category.assoc, ← Category.assoc (p.iso.hom.app X), symm] at eq
  change simpleScalar ℂ Y (g ≫ u.hom ≫ fᘁ ≫ e.inv) =
    -simpleScalar ℂ Y (f ≫ u.hom ≫ gᘁ ≫ e.inv)
  simpa using congrArg (simpleScalar ℂ Y) (eq =≫ e.inv)

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The transpose of the tensor product of two pairings transposes them
in reverse order. -/
theorem pivotalTranspose_tensor_pairing (p : PivotalStructure C) {X Y : C}
    (f : X ⟶ Yᘁ) (g : Y ⟶ Xᘁ) :
    pivotalTranspose p (X ⊗ Y) ((f ⊗ₘ g) ≫ (rightDualTensorIso X Y).inv) =
      ((p.iso.hom.app X ≫ gᘁ) ⊗ₘ (p.iso.hom.app Y ≫ fᘁ)) ≫ (rightDualTensorIso X Y).inv := by
  change p.iso.hom.app (X ⊗ Y) ≫ ((f ⊗ₘ g) ≫ (rightDualTensorIso X Y).inv)ᘁ = _
  apply (cancel_mono (rightDualTensorIso X Y).hom).mp
  rw [p.tensor, comp_rightAdjointMate]
  let d := rightDualTensorIso X Y
  change (((p.iso.hom.app X ⊗ₘ p.iso.hom.app Y) ≫
      ((rightDualTensorIso Yᘁ Xᘁ).inv ≫ (dualIso d).hom)) ≫
      (dualIso d).inv ≫ (f ⊗ₘ g)ᘁ) ≫ d.hom = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [FusionCenter.rightDualTensor_natural, Iso.inv_hom_id_assoc,tensorHom_comp_tensorHom]

/-- The symmetric duality of a tensor product with its dual. -/
theorem pivotalTranspose_dual_product (p : PivotalStructure C) (W : C) :
    let s := (p.iso.app W ⊗ᵢ Iso.refl (Wᘁ : C)) ≪≫ (rightDualTensorIso W Wᘁ).symm
    pivotalTranspose p (W ⊗ (Wᘁ : C)) s.hom = s.hom := by
  intro s
  change pivotalTranspose p (W ⊗ (Wᘁ : C))
      ((p.iso.hom.app W ⊗ₘ 𝟙 (Wᘁ : C)) ≫ (rightDualTensorIso W Wᘁ).inv) = _
  rw [pivotalTranspose_tensor_pairing,
    pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) W]
  have h : p.iso.hom.app W ≫ (𝟙 (Wᘁ : C))ᘁ = p.iso.hom.app W := by
    rw [rightAdjointMate_id]
    exact Category.comp_id _
  have h' : (p.iso.inv.app W)ᘁ ≫ (p.iso.hom.app W)ᘁ = 𝟙 (Wᘁ : C) := by
    rw [← comp_rightAdjointMate,Iso.hom_inv_id_app]
    exact rightAdjointMate_id
  rw [h,h']
  rfl

/-- Palcoux, Grothendieck rings of rank 5, §4.1, Lemma 4.1, p. 6. The object W need not be self-dual. -/
theorem secondIndicator_of_odd_dual_product (p : PivotalStructure C) {W X : C} [Simple X]
    (d : X ≅ Xᘁ) (odd : Odd (Module.finrank ℂ (X ⟶ W ⊗ (Wᘁ : C)))) :
    secondIndicator p X = 1 :=
  secondIndicator_of_odd_multiplicity p _ (pivotalTranspose_dual_product p W) d odd

/-- Squaring a self-dual simple cancels its sign. -/
theorem pivotalTranspose_square (p : PivotalStructure C) {X : C} [Simple X] (e : X ≅ Xᘁ) :
    let s := (e ⊗ᵢ e) ≪≫ (rightDualTensorIso X X).symm
    pivotalTranspose p (X ⊗ X) s.hom = s.hom := by
  intro s
  obtain ⟨c,hc,ht⟩ := selfDualSimple_indicator_sign p X e
  have h := ht e.hom
  change p.iso.hom.app X ≫ e.homᘁ = c • e.hom at h
  change pivotalTranspose p (X ⊗ X)
      ((e.hom ⊗ₘ e.hom) ≫ (rightDualTensorIso X X).inv) =
    (e.hom ⊗ₘ e.hom) ≫ (rightDualTensorIso X X).inv
  rw [pivotalTranspose_tensor_pairing,h]
  simp [tensorHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul,
    mul_self_eq_one_iff.mpr hc]

theorem secondIndicator_of_odd_square (p : PivotalStructure C) {X Y : C} [Simple X]
    [Simple Y] (d : X ≅ Xᘁ) (e : Y ≅ Yᘁ)
    (odd : Odd (Module.finrank ℂ (Y ⟶ X ⊗ X))) : secondIndicator p Y = 1 :=
  secondIndicator_of_odd_multiplicity p _ (pivotalTranspose_square p d) e odd

end CatLib
