/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:23:30 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjector
public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear
public import CatLib.CategoryTheory.Monoidal.RelativeCenterRetract

/-! # Support projections on central induction

A natural endomorphism of the identity acts on the index of the induction end.
The projection selecting the simple objects of a fusion subcategory commutes
with the relative crossing. Its image selects exactly the conjugates indexed
by that subcategory in the direct sum description of induction.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped Classical
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Act on the indexing object of the universal evaluation family. -/
def inductionIndexMap (V : C) (p : 𝟭 C ⟶ 𝟭 C) : inductionEnd V ⟶ inductionEnd V :=
  (inductionEndEquiv k _ V).symm (endEvaluation k V ≫ Functor.whiskerRight p (tensorRight V))

theorem inductionIndexMap_evaluation (V : C) (p : 𝟭 C ⟶ 𝟭 C) (U : C) :
    inductionIndexMap k V p ▷ U ≫ (endEvaluation k V).app U =
      (endEvaluation k V).app U ≫ p.app U ▷ V := by
  rw [← inductionEndEquiv_app, inductionIndexMap, Equiv.apply_symm_apply]
  rfl

theorem inductionIndexMap_comp (V : C) (p q : 𝟭 C ⟶ 𝟭 C) :
    inductionIndexMap k V p ≫ inductionIndexMap k V q = inductionIndexMap k V (p ≫ q) := by
  apply (inductionEndEquiv k _ V).injective
  ext U
  simp only [inductionEndEquiv_app, comp_whiskerRight, Category.assoc, inductionIndexMap_evaluation,
    NatTrans.comp_app]
  rw [← Category.assoc, inductionIndexMap_evaluation, Category.assoc]

/-- A natural operator on the indexing objects which commutes with left tensoring
by `T` acts on induction by an intertwiner at `T`. -/
theorem inductionIndexMap_comm (V T : C) (p : 𝟭 C ⟶ 𝟭 C)
    (hp : ∀ U, p.app (T ⊗ U) = T ◁ p.app U) :
    inductionIndexMap k V p ▷ T ≫ ((centralInductionObj k V).2.β T).hom =
      ((centralInductionObj k V).2.β T).hom ≫ T ◁ inductionIndexMap k V p := by
  let f := inductionIndexMap k V p
  let ev := endEvaluation k V
  let c := ((centralInductionObj k V).2.β T).hom
  apply endEvaluation_detects k V
  intro U
  change (f ▷ T ≫ c) ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ev.app U =
    (c ≫ T ◁ f) ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ev.app U
  calc
    _ = (α_ _ _ _).hom ≫ (f ▷ (T ⊗ U) ≫ ev.app (T ⊗ U)) ≫ (α_ _ _ _).hom := by
      rw [comp_whiskerRight, Category.assoc]
      erw [endCrossing_evaluation k V T U]
      monoidal
    _ = (α_ _ _ _).hom ≫ ev.app (T ⊗ U) ≫ (α_ _ _ _).hom ≫ T ◁ (p.app U ▷ V) := by
      rw [inductionIndexMap_evaluation, hp]
      monoidal
    _ = c ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ (f ▷ U ≫ ev.app U) := by
      rw [inductionIndexMap_evaluation, whiskerLeft_comp, ← Category.assoc, ← Category.assoc]
      rw [Category.assoc (α_ _ _ _).hom (ev.app (T ⊗ U))]
      erw [← endCrossing_evaluation k V T U]
      simp only [Category.assoc]
      rfl
    _ = _ := by monoidal

/-- The projector onto conjugates indexed by the subcategory, in the relative center. -/
def relativeInductionProjector (S : ClosedSimpleClasses k C) (V : C) :
    (RelativeCenter.restrict S.property.ι).obj (centralInductionObj k V) ⟶
      (RelativeCenter.restrict S.property.ι).obj (centralInductionObj k V) :=
  ⟨inductionIndexMap k V (simpleSupportProjector k S.mem),
    fun U => inductionIndexMap_comm k V U.obj _ (S.supportProjector_tensor_left U.property)⟩

theorem relativeInductionProjector_idempotent (S : ClosedSimpleClasses k C) (V : C) :
    relativeInductionProjector k S V ≫ relativeInductionProjector k S V =
      relativeInductionProjector k S V := by
  apply RelativeCenter.Hom.ext
  exact (inductionIndexMap_comp ..).trans (congrArg _ (simpleSupportProjector_idempotent S.mem))

/-- The support operator is diagonal in the sum of conjugates. -/
theorem inductionIndexMap_eq_diagonal (V : C) (P : SimpleClass C → Prop) :
    inductionIndexMap k V (simpleSupportProjector k P) =
      biproduct.map (fun i : SimpleClass C => if P i then 𝟙 ((i.rep ⊗ V) ⊗ i.repᘁ) else 0) := by
  apply biproduct.hom_ext
  intro i
  let E := (tensorRightHomLinearEquiv k (inductionEnd V) i.rep (i.repᘁ : C) (i.rep ⊗ V)).symm
  apply E.injective
  have h := inductionIndexMap_evaluation k V (simpleSupportProjector k P) i.rep
  rw [← inductionEndEquiv_app, inductionEndEquiv_app_rep, simpleSupportProjector_rep] at h
  erw [biproduct.map_π]
  by_cases hi : P i
  · erw [ite_eq_left hi, id_whiskerRight, Category.comp_id] at h
    rw [ite_eq_left hi, Category.comp_id]
    have ev := inductionEndEquiv_app_rep k (𝟙 (inductionEnd V)) i
    rw [Category.id_comp] at ev
    exact h.trans ev
  · rw [ite_eq_right hi, MonoidalPreadditive.zero_whiskerRight, comp_zero] at h
    rw [ite_eq_right hi, comp_zero, E.map_zero]
    exact h

variable (S : ClosedSimpleClasses k C) (V : C)
set_option quotPrecheck false in
local notation "W" => fun i : SimpleClass C => (i.rep ⊗ V) ⊗ i.repᘁ

/-- The relative induction object has one conjugate for each simple of the
testing subcategory and the crossing inherited from absolute induction. -/
def relativeInductionObj : RelativeCenter S.property.ι := by
  let i := biproduct.fromSubtype W S.mem
  let r := biproduct.toSubtype W S.mem
  have hp : r ≫ i = (relativeInductionProjector k S V).f :=
    (biproduct.toSubtype_fromSubtype W S.mem).trans (inductionIndexMap_eq_diagonal k V S.mem).symm
  exact RelativeCenter.retractObj (relativeInductionProjector k S V) i r (biproduct.fromSubtype_toSubtype ..) hp

/-- Relative induction is a retract of the restriction of absolute induction. -/
def relativeInductionRetract : Retract (relativeInductionObj k S V)
    ((RelativeCenter.restrict S.property.ι).obj (centralInductionObj k V)) := by
  let i := biproduct.fromSubtype W S.mem
  let r := biproduct.toSubtype W S.mem
  have hp : r ≫ i = (relativeInductionProjector k S V).f :=
    (biproduct.toSubtype_fromSubtype W S.mem).trans (inductionIndexMap_eq_diagonal k V S.mem).symm
  let hi := biproduct.fromSubtype_toSubtype W S.mem
  exact ⟨RelativeCenter.retractIncl (relativeInductionProjector k S V) i r hi hp, RelativeCenter.retractProj (relativeInductionProjector k S V) i r hi hp,
    RelativeCenter.Hom.ext hi⟩

/-- Relative induction multiplies the underlying FP dimension by the global
FP dimension of the testing fusion subcategory. -/
theorem fpDim_relativeInductionObj :
    fusionFPDim k (relativeInductionObj k S V).1 = S.fpDim * fusionFPDim k V := by
  change fusionFPDim k (⨁ Subtype.restrict S.mem W) = _
  rw [← fusionFPCharacter_of, character_sum_objects k, S.fpDim_eq_sum,
    Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Subtype.restrict, fusionFPCharacter_of, fusionFPDim_tensor, fusionFPDim_dual_rep]
  ring

end CatLib.FusionCenter
