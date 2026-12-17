/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:26:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleProductComparison
public import CatLib.FusionCategory.Morita.PreservedTranslations

/-! # Classification of products by their central comparisons

Two balanced pairings `T, U : M ⊠_D N ≃ P` into an invertible bimodule
are isomorphic, with both outer equivariances, precisely when they induce
the same isomorphism `G(F(Z)) ≅ H(Z)` on the center. The comparison of
universal products is a bimodule autoequivalence. It becomes isomorphic
to the identity exactly when it preserves the central translations.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §§5, 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite Limits Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k : Type u} [Field k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    {T U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "I" => BimoduleFunctor.id C E P.carrier
local instance (X : C) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft P.carrier X) :=
  (P.leftBy X).1
local instance (X : C) : (MonoidalLeftAction.actionLeft P.carrier X).Linear k := (P.leftBy X).2
local instance (Y : E) : PreservesFiniteColimits (MonoidalRightAction.actionRight P.carrier Y) :=
  (P.rightBy Y).1
local instance (Y : E) : (MonoidalRightAction.actionRight P.carrier Y).Linear k := (P.rightBy Y).2

/-- An isomorphism between the pairings fixes the product translation. -/
theorem IsEquivalent.preserves (h : T.IsEquivalent U) :
    (T.comparisonProduct e d).PreservedBy (U.comparisonProduct e d) (I) := by
  obtain ⟨i,hi⟩ := h
  intro Z p
  have q : (T.comparisonProduct e d).crossingNat Z = (U.comparisonProduct e d).crossingNat Z := by
    apply T.toRelativeDeligneTensorProduct.natTrans_ext
    intro m n
    change ((T.comparisonProduct e d).iso Z (x m n)).hom =
      ((U.comparisonProduct e d).iso Z (x m n)).hom
    let r := (BalancedBifunctor.forget.mapIso i).hom.app (m,n)
    apply (cancel_mono (r ⊵ᵣ (G.obj (F.obj Z)).1)).mp
    rw [comparisonProduct_app]
    have a := (U.comparisonProduct e d).naturality Z r
    erw [U.comparisonProduct_app e d Z m n] at a
    exact (hi.central e d Z m n).trans a
  change 𝟙 _ ≫ ((T.comparisonProduct e d).iso Z p).hom =
    ((U.comparisonProduct e d).iso Z p).hom ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  exact NatTrans.congr_app q p

/-- A change of target identifying two pairings also identifies their central translations. -/
theorem preservedBy_pair_equivalence (J : BimoduleCategoryEquivalence C E P.carrier P.carrier)
    {i : T.tensor.obj.postcompose J.functor.toFunctor ≅ U.tensor.obj}
    (h : BalancedBifunctor.IsLinearIso (T.outer.postcompose J.functor) U.outer i) :
    (T.comparisonProduct e d).PreservedBy (U.comparisonProduct e d) J.functor := by
  let Q := J.functor.toFunctor
  let ff := J.toEquivalence.fullyFaithfulFunctor
  let b := U.comparisonProduct e d
  let l := b.pull J.functor ff
  intro Z p
  let Y := (G.obj (F.obj Z)).1
  have q : (T.comparisonProduct e d).crossingNat Z = l.crossingNat Z := by
    apply T.toRelativeDeligneTensorProduct.natTrans_ext
    intro m n
    apply ff.map_injective
    apply (cancel_epi (μₗ Q Z.1 (x m n))).mp
    refine Eq.trans ?_ (b.pull_preservedBy J.functor ff Z _).symm
    change μₗ Q Z.1 (x m n) ≫ Q.map ((T.comparisonProduct e d).iso Z (x m n)).hom =
      (b.iso Z (Q.obj (x m n))).hom ≫ μₗ Q (mop Y) (x m n)
    rw [comparisonProduct_app, ← T.outer.centralIso_postcompose]
    apply congrArg (· ≫ μₗ Q (mop Y) (x m n))
    let r := (BalancedBifunctor.forget.mapIso i).hom.app (m,n)
    apply (cancel_mono (r ⊵ᵣ Y)).mp
    have a := b.naturality Z r
    erw [U.comparisonProduct_app e d Z m n] at a
    exact (h.central e d Z m n).trans a
  have w : ((T.comparisonProduct e d).iso Z p).hom = (l.iso Z p).hom := NatTrans.congr_app q p
  rw [w]
  exact b.pull_preservedBy J.functor ff Z p

variable [IsAlgClosed k] [CharZero k]

/-- The product translation detects equivalence of pairings when the target is invertible. -/
theorem isEquivalent_iff_preservedBy_id (p : P.HasInverse) :
    T.IsEquivalent U ↔ (T.comparisonProduct e d).PreservedBy (U.comparisonProduct e d) (I) := by
  refine ⟨fun h => h.preserves e d, fun h => ?_⟩
  obtain ⟨J,i,hi⟩ := T.exists_pair_equivalence U P.leftBy P.rightBy
  obtain ⟨j⟩ := p.translation_equivalence_unique (T := .refl C E _) (U := J) h
    (preservedBy_pair_equivalence e d J hi)
  exact ⟨_,(BalancedBifunctor.isLinearIso_of_trivialization T.outer j).trans hi⟩

variable {e d} {H : Center C ⥤ Center E} [H.Monoidal]
    {f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {v w : F ⋙ G ≅ H}

/-- The multiplication map on central objects is a complete invariant
of a product up to balanced bimodule isomorphism. -/
theorem Realizes.isEquivalent_iff (a : T.Realizes e d f v) (b : U.Realizes e d f w)
    (p : P.HasInverse) : T.IsEquivalent U ↔ v = w :=
  (isEquivalent_iff_preservedBy_id e d p).trans
    (CentralTranslationComparison.preservedBy_id_iff p a.intertwines b.intertwines)

end CatLib.BimoduleTensorProduct
