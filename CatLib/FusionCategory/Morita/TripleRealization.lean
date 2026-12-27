/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:58:33 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TripleTransport
public import CatLib.FusionCategory.Morita.PreservedTranslations
public import CatLib.FusionCategory.Morita.TranslationEquivalence
public import CatLib.TensorCategory.Module.TripleTarget

/-! # Realizing the two composites of central comparisons

A reassociation should respect both balancing squares and both outer
actions. Given a comparison up to a change of target, equality of the two
central translations lets us remove that change. This argument applies to
arbitrary triples of composable bimodule categories.

The component calculations and cancellation argument are generalized from
Ce Shen's `Grading.PicardTransport` and `Grading.PicardAssociativity`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u z
variable {k : Type u} [Field k] {C D E K : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} K]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k K]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k E K}
    {L : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {R : FiniteSemisimpleBimoduleCategory.{z,u} k D K}
    {X : FiniteSemisimpleBimoduleCategory.{z,u} k C K}
    {U : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier L.carrier}
    {V : BimoduleTensorProduct.{u,z} k C E K L.carrier P.carrier X.carrier}
    {W : BimoduleTensorProduct.{u,z} k D E K N.carrier P.carrier R.carrier}
    {S : BimoduleTensorProduct.{u,z} k C D K M.carrier R.carrier X.carrier}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center E ⥤ Center K}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    {a : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {b : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E)}
    {c : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor K)}
    {A : Center C ⥤ Center E} {B : Center D ⥤ Center K} {I : Center C ⥤ Center K}
    [A.Monoidal] [B.Monoidal] [I.Monoidal]
    {l : CentralTranslationComparison L.carrier (A ⋙ CenterOpposite.functor E)}
    {r : CentralTranslationComparison R.carrier (B ⋙ CenterOpposite.functor K)}
    {x : CentralTranslationComparison X.carrier (I ⋙ CenterOpposite.functor K)}
    {i : F ⋙ G ≅ A} {j : A ⋙ H ≅ I} {o : G ⋙ H ≅ B} {s : F ⋙ B ≅ I}

/-- The crossing through `(m ⊠ n) ⊠ p` induces the left composite on the center. -/
theorem Realizes.leftTriple [X.rightActionDual.IsEquivalence] (u : U.Realizes a b l i)
    (v : V.Realizes l c x j) :
    (U.leftTranslation V a b c).Intertwines x
      ((Functor.associator F G H).symm ≪≫ Functor.isoWhiskerRight i H ≪≫ j).hom := by
  have h := (V.comparisonProduct_intertwines u.intertwines
    (CentralTranslationComparison.intertwines_id c)).comp v.intertwines
  intro Z m
  rw [leftTranslation_app]
  have eq := h Z m
  change _ ≫ m ⊴ᵣ ((H.map (i.hom.app Z) ≫ 𝟙 _) ≫ j.hom.app Z).f = _ at eq
  change _ ≫ m ⊴ᵣ (𝟙 _ ≫ H.map (i.hom.app Z) ≫ j.hom.app Z).f = _
  rw [Category.id_comp]
  rw [Category.comp_id] at eq
  exact eq

/-- The crossing through `m ⊠ (n ⊠ p)` induces the right composite on the center. -/
theorem Realizes.rightTriple (w : W.Realizes b c r o) (t : S.Realizes a r x s) :
    (S.comparisonProduct a (W.comparisonProduct b c)).Intertwines x
      (Functor.isoWhiskerLeft F o ≪≫ s).hom := by
  have h := (S.comparisonProduct_intertwines
    (CentralTranslationComparison.intertwines_id a) w.intertwines).comp t.intertwines
  intro Z m
  have eq := h Z m
  change _ ≫ m ⊴ᵣ (((G ⋙ H).map (𝟙 (F.obj Z)) ≫ o.hom.app (F.obj Z)) ≫ s.hom.app Z).f = _ at eq
  rw [(G ⋙ H).map_id, Category.id_comp] at eq
  exact eq

/-- Remove a change of target from a comparison of iterated products.
The remaining isomorphism still respects both actions and both balances. -/
theorem exists_reassociation_of_preservedBy
    [IsAlgClosed k] [CharZero k] [X.rightActionDual.IsEquivalence] (p : X.HasInverse)
    (J : BimoduleCategoryEquivalence C K X.carrier X.carrier)
    (α : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J.functor.toFunctor ≅
      W.tensor.obj.tripleRight S.tensor.obj)
    (w : BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose J.functor) W.outer S.outer α)
    (h : (U.leftTranslation V a b c).PreservedBy
      (S.comparisonProduct a (W.comparisonProduct b c)) (BimoduleFunctor.id C K X.carrier)) :
    ∃ e : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight S.tensor.obj,
      BalancedBifunctor.IsReassociation U.outer V.outer W.outer S.outer e := by
  have hJ := U.preservedBy_reassociation V W S a b c J α w
  obtain ⟨e⟩ := p.translation_equivalence_unique (T := .refl C K _) (U := J) h hJ
  exact ⟨_, w.removeTarget e⟩

end CatLib.BimoduleTensorProduct
