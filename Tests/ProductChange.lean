/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:27:19 +08:00
-/
import CatLib.FusionCategory.Morita.ProductChange

/-! The changes in both directions are implemented by actual module functors. -/

noncomputable section
open CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FiniteSemisimpleBimoduleCategory
universe u
variable {k : Type u} [Field k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    {T U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center C ⥤ Center E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    {e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E)}
    {f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {v w : F ⋙ G ≅ H}
variable [IsAlgClosed k] [CharZero k] [M.rightActionDual.IsEquivalence]
    [N.rightActionDual.IsEquivalence] [P.rightActionDual.IsEquivalence]

example (J : BimoduleCategoryEquivalence C D M.carrier M.carrier) :
    ∃ α : F ≅ F, ∃ _ : α.hom.IsMonoidal, e.PreservedBy (reindexTranslation e α) J.functor :=
  e.exists_changeIso J

example (h : M.HasInverse) (α : F ≅ F) [α.hom.IsMonoidal] :
    ∃ J : BimoduleCategoryEquivalence C D M.carrier M.carrier,
      e.PreservedBy (reindexTranslation e α) J.functor :=
  e.exists_changeEquivalence h α

example (ht : T.Realizes e d f v) (hu : U.Realizes e d f w) (p : P.HasInverse)
    (α : F ≅ F) (β : G ≅ G) (γ : H ≅ H) [α.hom.IsMonoidal] [β.hom.IsMonoidal] [γ.hom.IsMonoidal]
    (J : BimoduleCategoryEquivalence C D M.carrier M.carrier)
    (L : BimoduleCategoryEquivalence D E N.carrier N.carrier)
    (K : BimoduleCategoryEquivalence C E P.carrier P.carrier)
    [J.functor.toFunctor.Linear k] [L.functor.toFunctor.Linear k] [K.functor.toFunctor.Linear k]
    (hJ : e.PreservedBy (reindexTranslation e α) J.functor)
    (hL : d.PreservedBy (reindexTranslation d β) L.functor)
    (hK : f.PreservedBy (reindexTranslation f γ) K.functor) :
    (T.ofTargetEquivalence K).IsEquivalent (U.ofSourceEquivalence J L) ↔
      v.hom ≫ γ.hom = Functor.whiskerRight α.hom G ≫ Functor.whiskerLeft F β.hom ≫ w.hom :=
  ht.change_iff hu p α β γ J L K hJ hL hK

#print axioms CatLib.CentralTranslationComparison.exists_changeIso
#print axioms CatLib.CentralTranslationComparison.exists_changeEquivalence
#print axioms CatLib.BalancedBifunctor.OuterActions.centralIso_precompose
#print axioms CatLib.BalancedBifunctor.OuterActions.centralIso_postcompose_map
#print axioms CatLib.BimoduleTensorProduct.Realizes.changeSource
#print axioms CatLib.BimoduleTensorProduct.Realizes.changeTarget
#print axioms CatLib.BimoduleTensorProduct.Realizes.change_iff
