/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:42:15 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ComparisonProduct
public import CatLib.TensorCategory.Module.TripleCrossing

/-!
# Transport through iterated relative tensor products

For the two parenthesizations of three relative tensor products, an
equivalence of targets equipped with a balanced reassociation identifies
their two central translations. Pointwise equality on the pure triples
suffices by two applications of the balanced universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open Functor.LaxLeftLinear FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u
variable {k : Type u} [Field k] {C D E K : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} K]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k K]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k E K}
    {L : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    {R : FiniteSemisimpleBimoduleCategory.{u+1,u} k D K}
    {X : FiniteSemisimpleBimoduleCategory.{u+1,u} k C K}
    (U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier L.carrier)
    (V : BimoduleTensorProduct.{u,u+1} k C E K L.carrier P.carrier X.carrier)
    (W : BimoduleTensorProduct.{u,u+1} k D E K N.carrier P.carrier R.carrier)
    (S : BimoduleTensorProduct.{u,u+1} k C D K M.carrier R.carrier X.carrier)
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center E ⥤ Center K}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (a : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (b : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))
    (c : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor K))
    (J : BimoduleCategoryEquivalence C K X.carrier X.carrier)

local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "lhs" m:max n:max p:max => V.tensor.obj.toFunctor.obj (mn m n,p)
local notation "Q" => J.functor.toFunctor

/-- A bimodule equivalence respects the specified translation comparisons
once their squares commute on all pure triples. -/
theorem preservedBy_of_pure_triples
    {A : Center C ⥤ Center K} [A.Monoidal]
    (d e : CentralTranslationComparison X.carrier (A ⋙ CenterOpposite.functor K))
    (h : ∀ Z m n p,
      μₗ Q Z.1 (lhs m n p) ≫ (Q).map (d.iso Z (lhs m n p)).hom =
        (e.iso Z ((Q).obj (lhs m n p))).hom ≫ μₗ Q (mop (A.obj Z).1) (lhs m n p)) :
    d.PreservedBy e J.functor := by
  let ff := J.toEquivalence.fullyFaithfulFunctor
  let l := e.pull J.functor ff
  let (Y : C) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft X.carrier Y) := (X.leftBy Y).1
  let (Y : C) : (MonoidalLeftAction.actionLeft X.carrier Y).Linear k := (X.leftBy Y).2
  let (Y : K) : PreservesFiniteColimits (MonoidalRightAction.actionRight X.carrier Y) := (X.rightBy Y).1
  let (Y : K) : (MonoidalRightAction.actionRight X.carrier Y).Linear k := (X.rightBy Y).2
  intro Z x
  have eq : d.crossingNat Z = l.crossingNat Z := by
    apply V.toRelativeDeligneTensorProduct.natTrans_ext
    intro y p
    let Y := V.tensor.obj.first p
    let : PreservesFiniteColimits Y := (V.tensor.property.1 p).1
    let : Y.Linear k := (V.tensor.property.1 p).2
    suffices Functor.whiskerLeft Y (d.crossingNat Z) = Functor.whiskerLeft Y (l.crossingNat Z)
      from NatTrans.congr_app this y
    apply U.toRelativeDeligneTensorProduct.natTrans_ext
    intro m n
    apply ff.map_injective
    exact (cancel_epi (μₗ Q Z.1 (lhs m n p))).mp
      ((h Z m n p).trans (e.pull_preservedBy J.functor ff Z _).symm)
  have w : (d.iso Z x).hom = (l.iso Z x).hom := NatTrans.congr_app eq x
  rw [w]
  exact e.pull_preservedBy J.functor ff Z x

variable [X.rightActionDual.IsEquivalence]

/-- The translation on the left-associated product, written with the
right-associated composite of center functors. -/
def leftTranslation :
    CentralTranslationComparison X.carrier ((F ⋙ G ⋙ H) ⋙ CenterOpposite.functor K) :=
  letI : (Functor.associator F G H).symm.hom.IsMonoidal :=
    inferInstanceAs (Functor.associator F G H).inv.IsMonoidal
  reindexTranslation (V.comparisonProduct (U.comparisonProduct a b) c)
    (Functor.associator F G H).symm

/-- Reassociation of functors changes the tensor constraint only. -/
theorem leftTranslation_app (Z : Center C) (x : X.carrier) :
    ((U.leftTranslation V a b c).iso Z x).hom =
      ((V.comparisonProduct (U.comparisonProduct a b) c).iso Z x).hom := by
  change (_ ≫ x ⊴ᵣ 𝟙 _) = _
  erw [MonoidalRightAction.actionHomRight_id, Category.comp_id]
  rfl

/-- A bimodule equivalence carrying the left-associated pairing to the
right-associated one, compatibly with both actions and both balancings,
intertwines the iterated central translations. -/
theorem preservedBy_reassociation
    (α : U.tensor.obj.tripleLeft V.tensor.obj ⋙ Q ≅ W.tensor.obj.tripleRight S.tensor.obj)
    (r : BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose J.functor) W.outer S.outer α) :
    (U.leftTranslation V a b c).PreservedBy
      (S.comparisonProduct a (W.comparisonProduct b c)) J.functor := by
  apply U.preservedBy_of_pure_triples V J
  intro Z m n p
  rw [leftTranslation_app, comparisonProduct_app, ← V.outer.centralIso_postcompose]
  let i := α.hom.app (m,n,p)
  let A := (H.obj (G.obj (F.obj Z))).1
  have w := r.central a b c (U.comparisonProduct a b) (W.comparisonProduct b c)
    Z m n p (U.comparisonProduct_app a b Z m n) (W.comparisonProduct_app b c (F.obj Z) n p)
  apply congrArg (· ≫ μₗ Q (mop A) (lhs m n p))
  apply (cancel_mono (α.hom.app (m,n,p) ⊵ᵣ A)).mp
  have h := (S.comparisonProduct a (W.comparisonProduct b c)).naturality Z i
  erw [S.comparisonProduct_app a _ Z m (W.tensor.obj.toFunctor.obj (n,p))] at h
  exact w.trans h

end CatLib.BimoduleTensorProduct
