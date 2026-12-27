/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:27:03 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ProductReindex
public import CatLib.FusionCategory.Morita.ProductClassification

/-! # Changes of representatives and the square on centers

A balanced bimodule isomorphism `K(T(m,n)) ≅ U(Jm,Ln)` exists exactly
when the induced changes on the three center functors satisfy
`v ≫ γ = (α ⋆ β) ≫ w`.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct.Realizes
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FiniteSemisimpleBimoduleCategory
universe u z
variable {k : Type u} [Field k] {C D E : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {M' : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N' : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P' : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {F' : Center C ⥤ Center D} {G' : Center D ⥤ Center E} {H' : Center C ⥤ Center E}
    [F'.Monoidal] [G'.Monoidal] [H'.Monoidal]
    {e' : CentralTranslationComparison M'.carrier (F' ⋙ CenterOpposite.functor D)}
    {d' : CentralTranslationComparison N'.carrier (G' ⋙ CenterOpposite.functor E)}
    {f' : CentralTranslationComparison P'.carrier (H' ⋙ CenterOpposite.functor E)}

    {U : BimoduleTensorProduct.{u,z} k C D E M'.carrier N'.carrier P'.carrier}
    {T : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center C ⥤ Center E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    {e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E)}
    {f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {v : F ⋙ G ≅ H} {w : F' ⋙ G' ≅ H'}
variable [IsAlgClosed k] [CharZero k] [M'.rightActionDual.IsEquivalence]
    [N'.rightActionDual.IsEquivalence] [P'.rightActionDual.IsEquivalence]

/-- The square of monoidal transformations on the center detects precisely
the equivalence of the two changed products, with both outer actions and
the middle balancing. -/
theorem change_iff (ht : T.Realizes e d f v) (hu : U.Realizes e' d' f' w) (p : P'.HasInverse)
    (α : F ≅ F') (β : G ≅ G') (γ : H ≅ H') [α.hom.IsMonoidal] [β.hom.IsMonoidal] [γ.hom.IsMonoidal]
    (J : BimoduleCategoryEquivalence C D M.carrier M'.carrier)
    (L : BimoduleCategoryEquivalence D E N.carrier N'.carrier)
    (K : BimoduleCategoryEquivalence C E P.carrier P'.carrier)
    [J.functor.toFunctor.Linear k] [L.functor.toFunctor.Linear k] [K.functor.toFunctor.Linear k]
    (hJ : e.PreservedBy (reindexTranslation e' α) J.functor)
    (hL : d.PreservedBy (reindexTranslation d' β) L.functor)
    (hK : f.PreservedBy (reindexTranslation f' γ) K.functor) :
    (T.ofTargetEquivalence K).IsEquivalent (U.ofSourceEquivalence J L) ↔
      v.hom ≫ γ.hom = Functor.whiskerRight α.hom G ≫ Functor.whiskerLeft F' β.hom ≫ w.hom := by
  rw [(ht.changeTarget γ K hK).isEquivalent_iff (hu.changeSource α β J L hJ hL) p]
  constructor
  · intro h
    have t := congrArg Iso.hom h
    change v.hom ≫ γ.hom = (Functor.whiskerRight α.hom G ≫ Functor.whiskerLeft F' β.hom) ≫ w.hom at t
    exact t.trans (Category.assoc ..)
  · intro h
    exact Iso.ext (h.trans (Category.assoc ..).symm)

end CatLib.BimoduleTensorProduct.Realizes
