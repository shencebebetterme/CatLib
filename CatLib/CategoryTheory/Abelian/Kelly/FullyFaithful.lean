/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:12:00 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Representable


/-! # Detection of full faithfulness by left exact presheaves

If restriction is an equivalence, the pullback of the representable
at F(X) represents evaluation at X. The representing map is exactly
the map of F on Hom modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {C D : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

variable {k} (F : Rex k C D)

abbrev pullLex : Lex k D ⥤ Lex k C := pull (ModuleCat.{u} k) F

variable [HasFiniteColimits C]

/-- The map on representables induced by F. -/
def comparison (X : C) : rep k X ⟶ (pullLex F).obj (rep k (F.obj.obj X)) :=
  sectionMap (H := (pullLex F).obj (rep k (F.obj.obj X))) (X := X) (𝟙 (F.obj.obj X))

theorem comparison_apply (X Y : C) (f : Y ⟶ X) :
    (comparison F X).hom.app (op Y) f = F.obj.map f :=
  comp_id (F.obj.map f)

theorem comparison_id (X : C) :
    (comparison F X).hom.app (op X) (𝟙 X) = 𝟙 (F.obj.obj X) := by
  rw [comparison_apply,F.obj.map_id]

variable [(pullLex F).IsEquivalence] (X : C)

theorem comparison_ext {H : Lex k D}
    {α β : (pullLex F).obj (rep k (F.obj.obj X)) ⟶ (pullLex F).obj H}
    (e : comparison F X ≫ α = comparison F X ≫ β) : α = β := by
  rw [← (pullLex F).map_preimage α, ← (pullLex F).map_preimage β]
  apply congrArg (pullLex F).map
  apply rep_ext
  have h := congrArg (fun t : rep k X ⟶ (pullLex F).obj H =>
    t.hom.app (op X) (𝟙 X)) e
  change α.hom.app (op X) ((comparison F X).hom.app (op X) (𝟙 X)) =
    β.hom.app (op X) ((comparison F X).hom.app (op X) (𝟙 X)) at h
  rw [comparison_id, ← (pullLex F).map_preimage α, ← (pullLex F).map_preimage β] at h
  exact h

variable [HasFiniteColimits D]

/-- Restriction identifies the two representables by the canonical map. -/
theorem comparison_isIso : IsIso (comparison F X) := by
  let E := pullLex F
  let H := E.objPreimage (rep k X)
  let e : E.obj H ≅ rep k X := E.objObjPreimageIso _
  let s := sectionMap (H := H) (X := F.obj.obj X) (e.inv.hom.app (op X) (𝟙 X))
  have he : comparison F X ≫ E.map s = e.inv := by
    apply rep_ext
    change (E.map s).hom.app (op X) ((comparison F X).hom.app (op X) (𝟙 X)) = _
    rw [comparison_id]
    exact sectionMap_id (H := H) (X := F.obj.obj X) _
  refine ⟨E.map s ≫ e.hom, ?_, ?_⟩
  · rw [← assoc,he,e.inv_hom_id]
  · apply comparison_ext F X
    rw [← assoc, ← assoc, he, e.inv_hom_id, id_comp, comp_id]

/-- All Hom maps of F are isomorphisms of k-modules. -/
def homIso (Y : C) : ModuleCat.of k (Y ⟶ X) ≅ ModuleCat.of k (F.obj.obj Y ⟶ F.obj.obj X) := by
  have := comparison_isIso F X
  exact ((leftExact k C (ModuleCat.{u} k)).ι.mapIso (asIso (comparison F X))).app (op Y)

theorem homIso_apply (Y : C) (f : Y ⟶ X) : (homIso F X Y).hom f = F.obj.map f :=
  comparison_apply F X Y f

/-- Recover full faithfulness just from restriction on linear left exact presheaves. -/
def fullyFaithful : F.obj.FullyFaithful where
  preimage {X Y} f := (homIso F Y X).inv f
  map_preimage {X Y} f := by
    rw [← homIso_apply F Y X]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homIso F Y X).inv_hom_id) f
  preimage_map {X Y} f := by
    rw [← homIso_apply F Y X]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homIso F Y X).hom_inv_id) f

end CatLib.Kelly
