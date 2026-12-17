/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:21:42 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Embedding
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Center.FactorizableCriterion
public import CatLib.TwoCategory.Local.Vacuum

/-! # Central actions and the regular module test

A functor to the coefficient category acts by right translations on
the regular left module. We apply this to braided lifts of central
functors into `Z(C)`.
We test the entire category of regular module endofunctors, including
all module transformations. In the case of the positive and negative
central lifts this is equivalent to the local loop category being Vec.

See Décoppet, *Drinfeld Centers and Morita Equivalence Classes of Fusion
2-Categories*, §§3.1 and 4.1. The tests below use the presented
bicategories of modules and do not assume a higher Morita comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v w

section Regular
variable {P : Type*} [Category* P]
    (k : Type u) [Field k] {D : Type v} [Category.{w} D] [MultifusionCategory k D]

/-- Translation by an object of the image of `F` as a strong module endofunctor. -/
def translate (F : P ⥤ D) : P ⥤ EndMonoidal (ModCat.regular k D) :=
  F ⋙ (ModCat.regularEnd k D).functor

/-- It suffices to test on the regular module, without choosing
presentations of other objects by separable algebras. -/
theorem translate_iff (F : P ⥤ D) :
    (translate k F).IsEquivalence ↔ F.IsEquivalence := by
  unfold translate
  exact ⟨fun _ => Functor.isEquivalence_of_comp_right F (ModCat.regularEnd k D).functor,
    fun _ => inferInstance⟩

variable [MonoidalCategory P] (F : P ⥤ D) [F.Monoidal]

instance translateMonoidal : (translate k F).Monoidal :=
  inferInstanceAs (F ⋙ (ModCat.regularEnd k D).functor).Monoidal

/-- The action on the regular module deloops to a pseudofunctor. -/
def action : Pseudofunctor (MonoidalSingleObj P) (ModCat.{w,v} k D) :=
  deloopAt (ModCat.regular k D) (translate k F)

/-- Local equivalence on this action automatically gives a condensation
embedding since the regular module admits a condensation to every module. -/
def actionEmbedding [IsAlgClosed k] [CharZero k] (h : (translate k F).IsEquivalence) :
    CondensationEmbedding (MonoidalSingleObj P) (ModCat.{w,v} k D) where
  functor := action k F
  onHom _ _ := h
  condenses M := ⟨MonoidalSingleObj.star _, ModCat.regular_condenses k D M⟩

end Regular

section Factorization
open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [BraidedFusionCategory k C]
    {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P)

/-- Acting by both central lifts on the regular center module gives
all module endofunctors fully faithfully precisely for a nondegenerate
braiding. Here `T` is an arbitrary Deligne product presentation. -/
theorem translation_iff_nondegenerate :
    (translate k (centerLift k C T)).IsEquivalence ↔ IsMugerNondegenerate C :=
  (translate_iff k _).trans (isFactorizable_iff_muger k C T)

/-- The same condition can be checked on the local module 2-category.
This recovers a braided linear equivalence on its regular loops. -/
theorem translation_iff_loops :
    letI := TwoVect.BraidedModCat.regularSymmetric k C
    (translate k (centerLift k C T)).IsEquivalence ↔
      Nonempty (LinearBraidedEquivalence k (EndMonoidal (TwoVect.BraidedModCat.regular k C))
        (FGModuleCat.{u} k)) :=
  (translation_iff_nondegenerate k C T).trans (TwoVect.BraidedModCat.loopsVec_iff k C).symm

end Factorization
end CatLib.TwoCategory.Structural
