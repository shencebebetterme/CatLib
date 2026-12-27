/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:28:11 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardModuleProduct

/-! # Moving a neutral object through a sector

Suppose a bimodule category is identified with a Picard module carrying
its positive right action. The two lineators of the identification give
a comparison between left and right multiplication. It respects all
balanced pairings with the prescribed right lineator.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LeftLinear Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u z
variable {k : Type u} [Field k] {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {M N L : Type (max z u)} [Category.{u} M] [Category.{u} N] [Category.{u} L]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
    [MonoidalLeftAction C N] [MonoidalRightAction C N] [BimoduleCategory C C N]
    [MonoidalLeftAction C L] [MonoidalRightAction C L] [BimoduleCategory C C L]
    {A B D : PicardModule k C}
    (J : BimoduleCategoryEquivalence C C M A.fusionBimodule.carrier)
local notation "F" => J.functor.toFunctor

/-- Comparison obtained by transporting both module structures to the
same action on the Picard representative. -/
def through (X : C) (m : M) : X ⊙ₗ m ≅ m ⊙ᵣ X :=
  J.toEquivalence.fullyFaithfulFunctor.preimageIso
    ((μₗIso F X m).symm ≪≫ μₗIso F (mop X) m)

@[reassoc] theorem through_spec (X : C) (m : M) :
    μₗ F X m ≫ (F).map (through J X m).hom = μₗ F (mop X) m := by
  have h : (F).map (through J X m).hom =
      (μₗIso F X m).inv ≫ (μₗIso F (mop X) m).hom :=
    J.toEquivalence.fullyFaithfulFunctor.map_preimage _
  rw [h]
  exact (μₗIso F X m).hom_inv_id_assoc _

@[reassoc] theorem through_charge {X Y : C} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ m ≫ (through J Y m).hom = (through J X m).hom ≫ m ⊴ᵣ f := by
  let : (F).IsEquivalence := J.toEquivalence.isEquivalence_functor
  apply (F).map_injective
  apply (cancel_epi (μₗ F X m)).mp
  rw [(F).map_comp,(F).map_comp,through_spec_assoc,← Category.assoc,
    ← μₗ_naturality_left,Category.assoc,through_spec]
  exact μₗ_naturality_left (F) f.mop m

@[reassoc] theorem through_naturality (X : C) {m n : M} (f : m ⟶ n) :
    X ⊴ₗ f ≫ (through J X n).hom = (through J X m).hom ≫ f ⊵ᵣ X := by
  let : (F).IsEquivalence := J.toEquivalence.isEquivalence_functor
  apply (F).map_injective
  apply (cancel_epi (μₗ F X m)).mp
  rw [(F).map_comp,(F).map_comp,through_spec_assoc,← Category.assoc,
    ← μₗ_naturality_right,Category.assoc,through_spec]
  exact μₗ_naturality_right (F) (mop X) f

private theorem positive_interchange (X Y : C) (m : A.fusionBimodule.carrier) :
    (αₗ X Y m).hom ≫ μₗ (MonoidalRightAction.actionRight A.fusionBimodule.carrier Y) X m =
      (αₗ (mop Y) (mop X) m).hom := by
  apply (cancel_mono (αₗ (mop Y) (mop X) m).inv).mp
  rw [Iso.hom_inv_id,A.positive_assoc_inv,SectionTransport.inverse_μ]
  change ((αₗ X Y m).hom ≫ (((αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m) ≫ (αₗ Y X m).hom)) ≫
    (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m = _
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft,Iso.inv_hom_id,id_actionHomLeft]

/-- Moving two neutral objects through a sector in succession. -/
theorem through_tensor (X Y : C) (m : M) :
    (through J (X ⊗ Y) m).hom ≫ (αₗ (mop Y) (mop X) m).hom =
      (αₗ X Y m).hom ≫ X ⊴ₗ (through J Y m).hom ≫
        μₗ (MonoidalRightAction.actionRight M Y) X m ≫ (through J X m).hom ⊵ᵣ Y := by
  let : (F).IsEquivalence := J.toEquivalence.isEquivalence_functor
  apply (F).map_injective
  apply (cancel_epi (μₗ F (X ⊗ Y) m)).mp
  simp only [Functor.map_comp]
  rw [through_spec_assoc,μₗ_associativity_assoc,← μₗ_naturality_right_assoc,
    ← actionHomRight_comp_assoc,through_spec]
  erw [μₗ_associativity (F) (mop Y) (mop X) m,
    ← reassoc_of% J.functor.interchange X m Y,
    ← μₗ_naturality_right (F) (mop Y) (through J X m).hom,
    ← actionHomRight_comp_assoc, through_spec, reassoc_of% positive_interchange (A := A) X Y ((F).obj m)]
  rfl

variable (K : BimoduleCategoryEquivalence C C N B.fusionBimodule.carrier)
    (H : BimoduleCategoryEquivalence C C L D.fusionBimodule.carrier)
    {T : BalancedBifunctor C M N L} {U : BalancedBifunctor C A.fusionBimodule.carrier
      B.fusionBimodule.carrier D.fusionBimodule.carrier}
    {l : T.OuterActions C C} {r : U.OuterActions C C}
    (t : BalancedBifunctor.PairChange l r J.functor K.functor H.functor)
    (s : ∀ m X n, (r.rightIso m n X).hom = (r.leftIso X m n).hom ≫ (U.balance m X n).hom)
local notation "p" => H.functor.toFunctor
local notation "q" => K.functor.toFunctor

include t s in
/-- Left and right multiplication on the output agree after crossing
each input and applying the middle balancing. -/
theorem through_pair (X : C) (m : M) (n : N) :
    (through H X (T.toFunctor.obj (m,n))).hom ≫ (l.rightIso m n X).hom =
      (l.leftIso X m n).hom ≫ T.contract X (through J X m).hom (through K X n).hom := by
  let : (p).IsEquivalence := H.toEquivalence.isEquivalence_functor
  apply (p).map_injective
  apply (cancel_epi (μₗ p X (T.toFunctor.obj (m,n)))).mp
  apply (cancel_mono (t.app m (n ⊙ᵣ X)).hom).mp
  simp only [BalancedBifunctor.contract_eq,CategoryTheory.Functor.map_comp,Category.assoc]
  erw [through_spec_assoc,t.right,t.second,t.balance_assoc,t.first_assoc (through J X m).hom n,t.left_assoc X m n,s,
    BalancedBifunctor.contract_eq]
  have e : μₗ F X m ≫ (F).map (through J X m).hom ≫ δₗ F (mop X) m = 𝟙 _ := by
    rw [through_spec_assoc]
    exact (μₗIso F (mop X) m).hom_inv_id
  let R := U.first ((q).obj n)
  let S := U.second ((F).obj m)
  have l₁ : R.map (μₗ F X m) ≫ R.map ((F).map (through J X m).hom) ≫
      R.map (δₗ F (mop X) m) = 𝟙 _ := by
    rw [← R.map_comp,← R.map_comp,e,R.map_id]
  have l₂ : S.map (μₗ q X n) ≫ S.map ((q).map (through K X n).hom) = S.map (μₗ q (mop X) n) := by
    rw [← S.map_comp,through_spec]
  simp only [Category.assoc]
  erw [l₂, reassoc_of% l₁]
  rfl

end CatLib.PicardModule
