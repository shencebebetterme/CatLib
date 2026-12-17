/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:26:37 +08:00
-/
module

public import CatLib.TwoCategory.Morita.IntertwinerCells

/-! # Regular evaluation with values in bimodule functors

For pseudofunctors `F, H : ModCat k A ⥤ᵖ ModCat k C`, the components at
the regular module are bimodule functors. Over an algebraically closed
field of characteristic zero every bimodule transformation between
these components extends to a unique modification on all modules.

This is the statement on modifications in the Eilenberg–Watts
comparison, with the two commuting actions made explicit. Compare
Décoppet, *The Morita Theory of Fusion 2-Categories*, Theorem 5.1.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita
open CategoryTheory Bicategory Pseudofunctor StrongTrans
universe w v u d t e
variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [MultifusionCategory k A]
    {C : Type e} [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    (F H : ModCat.{v,u} k A ⥤ᵖ ModCat.{d,t} k C)

/-- Evaluation on pseudonatural transformations and modifications, with
both module structures on the image of the regular object. -/
def bimoduleEvaluation :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    (F ⟶ H) ⥤ BimoduleFunctor C A (imageAction k A F).base (imageAction k A H).base := by
  letI := (imageAction k A F).rightAction
  letI := (imageAction k A H).rightAction
  letI := (imageAction k A F).bimodule
  letI := (imageAction k A H).bimodule
  exact (evaluation k A _).mapFunctor F H ⋙
    Actions.intertwiners (imageAction k A F) (imageAction k A H)

/-- The underlying functor is the component at the regular module. -/
theorem bimoduleEvaluation_obj (η : F ⟶ H) :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    ((bimoduleEvaluation k A F H).obj η).toFunctor =
      (η.app (ModCat.regular k A)).obj.toFunctor := rfl

/-- All the resulting bimodule functors are right exact and linear. -/
theorem bimoduleEvaluation_rightExact (η : F ⟶ H) :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    rightExactLinear k (imageAction k A F).base (imageAction k A H).base
      ((bimoduleEvaluation k A F H).obj η).toFunctor :=
  (η.app (ModCat.regular k A)).property

variable [IsAlgClosed k] [CharZero k]

/-- Full faithfulness for actual bimodule transformations. -/
def bimoduleEvaluationFullyFaithful :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    (bimoduleEvaluation k A F H).FullyFaithful := by
  letI := (imageAction k A F).rightAction
  letI := (imageAction k A H).rightAction
  letI := (imageAction k A F).bimodule
  letI := (imageAction k A H).bimodule
  exact (evaluationFullyFaithful k A F H).comp
    (Functor.FullyFaithful.ofFullyFaithful
      (Actions.intertwiners (imageAction k A F) (imageAction k A H)))

/-- The bijection on modifications sends a modification to its component
at the regular module, now a bimodule transformation. -/
def bimoduleModificationEquiv {F H : ModCat.{v,u} k A ⥤ᵖ ModCat.{d,t} k C} (η θ : F ⟶ H) :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    (η ⟶ θ) ≃ ((bimoduleEvaluation k A F H).obj η ⟶ (bimoduleEvaluation k A F H).obj θ) :=
  (bimoduleEvaluationFullyFaithful k A F H).homEquiv

/-- The underlying natural transformation is the component at the
regular module, without any auxiliary choices. -/
theorem bimoduleModificationEquiv_apply {F H : ModCat.{v,u} k A ⥤ᵖ ModCat.{d,t} k C}
    {η θ : F ⟶ H} (Γ : η ⟶ θ) :
    letI := (imageAction k A F).rightAction
    letI := (imageAction k A H).rightAction
    letI := (imageAction k A F).bimodule
    letI := (imageAction k A H).bimodule
    (bimoduleModificationEquiv k A η θ Γ).hom =
      (Γ.as.app (ModCat.regular k A)).hom.hom := rfl

end CatLib.TwoCategory.Morita
