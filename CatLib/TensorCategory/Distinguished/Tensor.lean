/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:14:16 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Invertible

/-! # The simple top of a dual projective (EGNO 6.4.2)

EGNO's left dual is Mathlib's right dual. Thus if `P` covers `X`, the top of
`Pᘁ` is the opposite dual `ᘁX` tensored on the right by the distinguished object.
The statements apply to arbitrary choices of projective covers.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- An equivalence carries projective covers to projective covers. Pull a competing
projective epimorphism back along essential surjectivity and fullness. -/
theorem IsProjectiveCover.map_of_equivalence {C E : Type*} [Category* C] [Category* E]
    [Abelian C] [Abelian E] {P X : C} {p : P ⟶ X} (hp : IsProjectiveCover p)
    (F : C ⥤ E) [F.IsEquivalence] : IsProjectiveCover (F.map p) := by
  have := hp.epi
  refine ⟨(F.asEquivalence.map_projective_iff P).mpr hp.projective, inferInstance, ?_⟩
  intro Q q hQ hq
  let A := F.objPreimage Q
  let e : F.obj A ≅ Q := F.objObjPreimageIso Q
  have ha := (F.asEquivalence.map_projective_iff A).mp (Projective.of_iso e.symm hQ)
  let r := F.preimage (e.hom ≫ q)
  have er : F.map r = e.hom ≫ q := F.map_preimage _
  have hr : Epi r := F.epi_of_epi_map (by rw [er]; infer_instance)
  obtain ⟨g, hg, he⟩ := hp.factors r ha hr
  exact ⟨e.inv ≫ F.map g, inferInstance,
    by rw [Category.assoc, ← F.map_comp, he, er, Iso.inv_hom_id_assoc]⟩

/-- Cancel the invertible factor after taking the opposite dual. -/
private noncomputable def dualTopCancel {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {D : C} (t : IsTensorInvertible D) (X : C) :
    D ⊗ (((ᘁX : C) ⊗ D)ᘁ : C) ≅ X := by
  have := (t.pairing_isIso (Dᘁ : C)).2
  let e : ((ᘁX : C)ᘁ : C) ≅ X :=
    rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact (LeftRigidCategory.leftDual X).exact
  exact whiskerLeftIso D (rightDualTensorIso (ᘁX : C) D) ≪≫
    (α_ D (Dᘁ : C) ((ᘁX : C)ᘁ : C)).symm ≪≫
    ((asIso (η_ D (Dᘁ : C))).symm ⊗ᵢ e) ≪≫ λ_ X

namespace IsDistinguishedObject

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {D : C} (hD : IsDistinguishedObject D)
include hD

/-- The predicted top of the dual projective is simple. -/
theorem simple_dual_top (X : C) [Simple X] : Simple ((ᘁX : C) ⊗ D) := by
  have := (hD.isTensorInvertible k).isEquivalence_tensorRight
  have := simple_leftDual_of_simple k X
  exact simple_obj (tensorRight D) (ᘁX : C)

variable {P X : C} [Simple X] {p : P ⟶ X}

/-- EGNO 6.4.2. The distinguished Hom formula supplies a nonzero map to the
predicted simple top. Indecomposability makes this epimorphism a cover. -/
theorem dual_cover (hp : IsProjectiveCover p) :
    ∃ q : (Pᘁ : C) ⟶ (ᘁX : C) ⊗ D, IsProjectiveCover q := by
  have := hp.projective
  have := hp.epi
  have := projective_dual P
  have := hD.simple_dual_top k X
  have pos : 0 < Module.finrank k ((Pᘁ : C) ⟶ (ᘁX : C) ⊗ D) := by
    rw [hD.finrank_hom_dual k P _,
      (Linear.homCongr k (Iso.refl P) (dualTopCancel (hD.isTensorInvertible k) X)).finrank_eq]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨p, fun h => Simple.not_isZero X (IsZero.of_epi_eq_zero p h)⟩
  obtain ⟨q, hq⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  have := epi_of_nonzero_to_simple hq
  exact ⟨q, isProjectiveCover_of_indecomposable k (indecomposable_rightDual (hp.indecomposable k)) q⟩

/-- EGNO 6.4.2, simple-object formula for any choice of the top of `Pᘁ`. -/
theorem dual_simple_iso {Y : C} [Simple Y] {q : (Pᘁ : C) ⟶ Y}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) :
    Nonempty (Y ≅ (ᘁX : C) ⊗ D) := by
  have := hD.simple_dual_top k X
  obtain ⟨_, hr⟩ := hD.dual_cover k hp
  exact hq.simple_iso k hr (Iso.refl _)

/-- EGNO 6.4.2, projective-object formula. Tensor the cover of the opposite
dual by the distinguished object and use uniqueness of projective covers. -/
theorem dual_projective_iso {Q : C} {q : Q ⟶ (ᘁX : C)}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) :
    Nonempty ((Pᘁ : C) ≅ Q ⊗ D) := by
  have := (hD.isTensorInvertible k).isEquivalence_tensorRight
  obtain ⟨_, hr⟩ := hD.dual_cover k hp
  exact hr.nonempty_iso k (hq.map_of_equivalence (tensorRight D))

end IsDistinguishedObject
end CatLib
