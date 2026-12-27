/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:00:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularBraiding
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Detecting braided functors to the center by their bimodule actions -/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory D]

section
variable {F G : D ⥤ C} [F.Monoidal] [G.Monoidal]
theorem intertwine_crossing (e : F ≅ G) [e.hom.IsMonoidal] (X Y : D) :
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ (μ G X Y ≫ G.map (β_ X Y).hom ≫ δ G Y X) =
      (μ F X Y ≫ F.map (β_ X Y).hom ≫ δ F Y X) ≫ (e.hom.app Y ⊗ₘ e.hom.app X) := by
  apply (cancel_mono (μ G Y X)).mp
  simp only [Category.assoc,δ_μ,Category.comp_id]
  rw [← Category.assoc, ← NatTrans.IsMonoidal.tensor,Category.assoc,← e.hom.naturality,
    ← NatTrans.IsMonoidal.tensor,δ_μ_assoc]
end

local notation "B" => BimoduleFunctor C C C C
local notation "R" => regularCenter C

variable (T : D ⥤ (BimoduleFunctor C C C C)ᴹᵒᵖ) [T.Monoidal]

/-- The image of the source braiding interchanges the two actions. -/
def InterchangesBraiding : Prop := ∀ X Y : D,
  Interchanges (T.obj X).unmop (T.obj Y).unmop
    (μ T X Y ≫ T.map (β_ X Y).hom ≫ δ T Y X).unmop

variable {T}

/-- This compatibility is invariant under monoidal isomorphisms. -/
theorem InterchangesBraiding.of_iso {U : D ⥤ (BimoduleFunctor C C C C)ᴹᵒᵖ} [U.Monoidal]
    (h : InterchangesBraiding T) (e : T ≅ U) [e.hom.IsMonoidal] : InterchangesBraiding U := by
  intro X Y
  apply (h X Y).of_iso ((unmopFunctor B).mapIso (e.app X)) ((unmopFunctor B).mapIso (e.app Y))
  exact congrArg (unmopFunctor B).map (intertwine_crossing e X Y)

/-- A tensor functor to the center is braided if its action on the
regular bimodule interchanges functors on the two factors. -/
@[implicit_reducible] def braidedOfInterchange (L : D ⥤ Center C) [L.Monoidal]
    (h : InterchangesBraiding (L ⋙ R)) : L.Braided where
  braided X Y := by
    have e := (h X Y).unique (regular_braiding (L.obj X) (L.obj Y))
    have q := Quiver.Hom.unmop_inj e
    apply (R).map_injective
    apply (cancel_epi (μ R (L.obj X) (L.obj Y))).mp
    apply (cancel_mono ((R).map (δ L Y X) ≫ δ R (L.obj Y) (L.obj X))).mp
    change (μ R _ _ ≫ (R).map (μ L X Y)) ≫ (R).map (L.map (β_ X Y).hom) ≫
      (R).map (δ L Y X) ≫ δ R _ _ = _ at q
    simp only [Functor.map_comp, Category.assoc] at q ⊢
    rw [← (R).map_comp_assoc (μ L Y X) (δ L Y X),μ_δ,(R).map_id,Category.id_comp]
    exact q

variable (T)

/-- Compare an action with the regular action of its associated central functor. -/
def regularComparison : T ≅ (T ⋙ (regularCenterEquivalence C).inverse) ⋙ regularCenter C :=
  (Functor.rightUnitor T).symm ≪≫
    Functor.isoWhiskerLeft T (regularCenterEquivalence C).counitIso.symm ≪≫
    (Functor.associator T (regularCenterEquivalence C).inverse (regularCenter C)).symm

instance : (regularComparison T).hom.IsMonoidal := by
  let e := regularCenterEquivalence C
  let : e.functor.Monoidal := regularCenter_monoidal C
  let : e.inverse.Monoidal := e.inverseMonoidal
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  simp only [regularComparison,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom]
  infer_instance

/-- In particular, use the canonical inverse to the regular action. -/
@[implicit_reducible] def inverseBraided (h : InterchangesBraiding T) :
    (T ⋙ (regularCenterEquivalence C).inverse).Braided :=
  braidedOfInterchange _ (h.of_iso (regularComparison T))

end CatLib.BimoduleFunctor
