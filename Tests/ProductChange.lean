import CatLib.FusionCategory.Morita.ProductReindex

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

#print axioms CatLib.CentralTranslationComparison.exists_changeIso
#print axioms CatLib.CentralTranslationComparison.exists_changeEquivalence
#print axioms CatLib.BalancedBifunctor.OuterActions.centralIso_precompose
#print axioms CatLib.BalancedBifunctor.OuterActions.centralIso_postcompose_map
#print axioms CatLib.BimoduleTensorProduct.Realizes.changeSource
#print axioms CatLib.BimoduleTensorProduct.Realizes.changeTarget
