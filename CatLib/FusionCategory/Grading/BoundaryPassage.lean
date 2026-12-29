/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:41:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorCrossing
public import CatLib.FusionCategory.Morita.PicardPositiveSection

/-!
# A change of Picard sectors detected by the twisted charge

The left module lineator commutes with the twisted charge exactly when
the induced central translation identifies the negative sections. Thus
the original boundary map can be recovered on actual module arrows.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction FusionCenter
open Functor.LaxLeftLinear CentralTranslationComparison
open FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {M N : PicardModule k C} (e : ModuleEquivalence C M.carrier N.carrier)

local notation "F" => e.toFunctor
local notation "J" => M.bimoduleEquivalence N e

theorem translate_negative (Z : Center C) {X : C}
    (f : (N.centralTransport.obj Z).1 ⟶ X) (m : M.fusionBimodule.carrier) :
    let a := (((transportFunctor.{u,z} k C).map (ofEquivalence e)).app Z).f ≫ f
    μₗ F Z.1 m ≫ (F).map ((M.translation.iso Z m).hom ≫ a ⊵ₗ m) =
      ((N.translation.iso Z ((F).obj m)).hom ≫ f ⊵ₗ (F).obj m) ≫ μₗ F X m := by
  intro a
  let i := M.translation.changeIso N.translation (J)
  let r := reindexTranslation N.translation i
  have w : μₗ F Z.1 m ≫ (F).map (M.translation.iso Z m).hom =
      (r.iso Z ((F).obj m)).hom ≫ μₗ F (M.centralTransport.obj Z).1 m :=
    M.translation.changeIso_preservedBy N.translation (J) Z m
  have h : (r.iso Z ((F).obj m)).hom ≫ (i.hom.app Z).f ⊵ₗ (F).obj m =
      (N.translation.iso Z ((F).obj m)).hom := reindexTranslation_app N.translation i Z _
  erw [(F).map_comp,reassoc_of% w,← μₗ_naturality_left F a m,← Category.assoc]
  change ((r.iso Z ((F).obj m)).hom ≫ ((i.hom.app Z).f ≫ f) ⊵ₗ (F).obj m) ≫ _ = _
  rw [comp_actionHomLeft,← Category.assoc _ _ (f ⊵ₗ _),h]

/-- The crossing equation reflects equality of the transported charge labels. -/
theorem translate_negative_iff (Z : Center C) (W : Center C)
    (s : M.centralTransport.obj Z ⟶ W) (t : N.centralTransport.obj Z ⟶ W) :
    (∀ m : M.fusionBimodule.carrier,
      μₗ F Z.1 m ≫ (F).map ((M.translation.iso Z m).hom ≫ s.f ⊵ₗ m) =
        ((N.translation.iso Z ((F).obj m)).hom ≫ t.f ⊵ₗ (F).obj m) ≫ μₗ F W.1 m) ↔
    ((transportFunctor.{u,z} k C).map (ofEquivalence e)).app Z ≫ t = s := by
  have h := translate_negative.{u,z} e Z t.f
  constructor
  · intro p
    apply Center.ext
    apply positive_ext.{u,z} M
    intro m
    let : (F).IsEquivalence := (J).toEquivalence.isEquivalence_functor
    exact (cancel_epi (M.translation.iso Z m).hom).mp
      ((F).map_injective ((cancel_epi (μₗ F Z.1 m)).mp ((h m).trans (p m).symm)))
  · rintro rfl
    exact h

omit [IsAlgClosed k] [CharZero k] in
/-- Switching from a crossing to its inverse exchanges the two lineators. -/
theorem inverse_square {m : M.fusionBimodule.carrier} {X Y : C}
    (a : Y ⊙ₗ m ≅ X ⊙ₗ m) (b : Y ⊙ₗ (F).obj m ≅ X ⊙ₗ (F).obj m) :
    μₗ F X m ≫ (F).map a.inv = b.inv ≫ μₗ F Y m ↔
      μₗ F Y m ≫ (F).map a.hom = b.hom ≫ μₗ F X m := by
  rw [← cancel_epi b.hom,← cancel_mono ((F).map a.hom),Iso.hom_inv_id_assoc,
    Category.assoc,Category.assoc,← (F).map_comp,Iso.inv_hom_id,(F).map_id,Category.comp_id,eq_comm]

end CatLib.PicardModule
