/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:25:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.FusionCategory.Dimension.DimensionOne

/-! # The tower of cyclic extensions in prime-power dimension (EGNO 9.14.3)

A grading of a fusion subcategory has a neutral part in the same ambient
category. Passing to this neutral part divides the dimension by the order
of the grading group. Applying this inside one ambient category gives the
tower of cyclic extensions used in the nilpotence corollary.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
attribute [local instance] fusionCategory
variable [Fintype (SimpleClass S.Category)] {G : Type*} [Group G] (d : FusionGrading k S.Category G)
local notation "deg" => fun i : {i // S.mem i} => d.degree (S.simpleEquiv.symm i)

/-- The grading on the simple labels, read in the ambient category. -/
theorem degree_mul (i j l : {i // S.mem i})
    (m : fusionMultiplicity k i.val.rep j.val.rep l.val.rep ≠ 0) :
    deg l = deg i * deg j := by
  apply d.mul_degree
  apply (fusion_coeff_ne_zero_iff k _ _ _).mpr
  apply (finrank_pos_iff_exists_ne_zero (R := k)).mp
  apply Nat.pos_of_ne_zero
  change fusionMultiplicity k _ _ _ ≠ 0
  rw [S.multiplicity]
  simpa only [Equiv.apply_symm_apply] using m

/-- The labels of the neutral component, retained in the original ambient category. -/
def neutralLabels : ClosedSimpleClasses k C :=
  .ofTensorClosed k (fun i => ∃ hi : S.mem i, deg ⟨i,hi⟩ = 1)
    ⟨S.unit, by
      let u := fusionUnitClass (C := S.Category) k
      have e : S.simpleEquiv u = ⟨fusionUnitClass k,S.unit⟩ := Subtype.ext S.unit_label
      change d.degree (S.simpleEquiv.symm _) = 1
      rw [← e,Equiv.symm_apply_apply]
      exact d.degree_unit⟩
    (fun i j l ⟨hi,ei⟩ ⟨hj,ej⟩ m =>
      ⟨S.mul i j l hi hj m, (S.degree_mul d ⟨i,hi⟩ ⟨j,hj⟩ _ m).trans (by rw [ei,ej,one_mul])⟩)

theorem neutral_fpDim [Fintype G] (faithful : Function.Surjective d.degree) :
    S.fpDim = (Fintype.card G : ℝ) * (S.neutralLabels d).fpDim := by
  let B := fusionBasedRingData (C := S.Category) k
  change fusionGlobalFPDim (C := S.Category) k = _
  rw [fusionGlobalFPDim_eq_basedRing]
  rw [B.globalFPDim_eq_card_mul_neutral d (fusionBasedRingData_isFusion k).2 faithful]
  congr 1
  let T := S.neutralLabels d
  let w (i : SimpleClass C) := fusionFPDim k i.rep ^ 2
  have eval (i : SimpleClass S.Category) :
      B.fpDim (B.basis i) ^ 2 = w (S.simpleEquiv i).val := by
    change (fusionBasedRingData k).fpDim (fusionClassBasis k i) ^ 2 = _
    rw [← fusionObjectClass_rep,← fusionFPDim_eq_basedRing,S.fpDim_obj]
    exact congrArg (· ^ 2) (fusionFPDim_iso k (S.underlyingRepIso i)).symm
  let e : {i : SimpleClass S.Category // d.degree i = 1} ≃ {i : SimpleClass C // T.mem i} :=
    { toFun i := ⟨(S.simpleEquiv i.val).val,(S.simpleEquiv i.val).property,by simpa using i.property⟩
      invFun i := ⟨S.simpleEquiv.symm ⟨i.val,i.property.choose⟩,i.property.choose_spec⟩
      left_inv i := Subtype.ext (S.simpleEquiv.symm_apply_apply i.val)
      right_inv i := by
        apply Subtype.ext
        change (S.simpleEquiv (S.simpleEquiv.symm ⟨i.val,i.property.choose⟩)).val = i.val
        rw [Equiv.apply_symm_apply] }
  change B.componentFPDim d 1 = T.fpDim
  rw [BasedRingData.componentFPDim,← Finset.sum_filter,T.fpDim_eq_sum]
  rw [Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter (fun j => d.degree j = 1) ↔ d.degree i = 1),
    Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter T.mem ↔ T.mem i)]
  exact Fintype.sum_equiv e _ _ fun i => eval i.val

variable {p : ℕ} (q : FusionGrading k S.Category (Multiplicative (ZMod p)))

/-- The cyclic extension in the ambient category of its neutral subcategory. -/
theorem neutral_cyclicExtension (hp : 0 < p) (faithful : Function.Surjective q.degree) :
    IsCyclicFusionExtension (S.neutralLabels q).property S.property := by
  let label (i : {i : SimpleClass C // S.property i.rep}) : {i // S.mem i} :=
    ⟨i.val,(S.simple_rep i.val).mp i.property⟩
  let f (i : {i : SimpleClass C // S.property i.rep}) :=
    (q.degree (S.simpleEquiv.symm (label i))).toAdd
  refine ⟨((S.neutralLabels q).property_le_iff S).mpr (fun i h => h.choose),p,hp,f,?_,?_,?_⟩
  · intro g
    obtain ⟨j,h⟩ := faithful (Multiplicative.ofAdd g)
    let i := S.simpleEquiv j
    refine ⟨⟨i.val,(S.simple_rep i.val).mpr i.property⟩,?_⟩
    change (q.degree (S.simpleEquiv.symm i)).toAdd = g
    rw [S.simpleEquiv.symm_apply_apply]
    exact congrArg Multiplicative.toAdd h
  · intro i
    rw [(S.neutralLabels q).simple_rep]
    change (∃ hi : S.mem i.val, q.degree (S.simpleEquiv.symm ⟨i.val,hi⟩) = 1) ↔ _
    exact ⟨fun ⟨_,h⟩ => congrArg Multiplicative.toAdd h, fun h => ⟨(label i).property,congrArg Multiplicative.ofAdd h⟩⟩
  · rintro i j l ⟨u,hn⟩
    exact congrArg Multiplicative.toAdd (S.degree_mul q (label i) (label j) (label l)
      (Nat.pos_iff_ne_zero.mp (finrank_pos_iff_exists_ne_zero.mpr ⟨u,hn⟩)))

end CatLib.ClosedSimpleClasses

