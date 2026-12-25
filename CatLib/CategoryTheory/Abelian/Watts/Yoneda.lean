/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:02:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.HomTo
public import CatLib.CategoryTheory.Linear.ModuleObjects.Basic


/-! # The contravariant Hom criterion as an equivalence of categories

Natural transformations recover precisely the maps commuting with the
output ring action. The module objects use only the canonical ℤ-linearity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

open ModuleObjects

/-- Every ring action is compatible with the canonical ℤ-linearity. -/
def withAction (B : C) (ρ : S →+* End B) : ModuleObjects ℤ S C :=
  ⟨B, { __ := ρ, commutes' n := by simp }⟩

variable (S C)

abbrev continuousProperty : ObjectProperty (C ⥤ ModuleCat.{u} S) := Continuous

/-- Postcomposition by an intertwiner of left actions. -/
def yoneda : ModuleObjects ℤ S C ⥤ Cᵒᵖ ⥤ ModuleCat.{u} S where
  obj B := homTo B.obj B.ρ.toRingHom
  map {B D} f := {
    app X := ModuleCat.homEquiv.symm {
      toFun g := g ≫ hom f
      map_add' g h := Preadditive.add_comp _ _ _ g h (hom f)
      map_smul' a g := by
        change (g ≫ (B.ρ a).asHom) ≫ hom f = (g ≫ hom f) ≫ (D.ρ a).asHom
        rw [assoc, comm f, assoc] }
    naturality X Y g := ModuleCat.hom_ext (LinearMap.ext fun x => assoc g.unop x (hom f)) }
  map_id B := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun g => comp_id g))
  map_comp f g := NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun h => (assoc h (hom f) (hom g)).symm))

variable {S C} {B D : ModuleObjects ℤ S C} (η : (yoneda S C).obj B ⟶ (yoneda S C).obj D)

theorem yoneda_app (X : C) (g : X ⟶ B.obj) :
    η.app (op X) g = g ≫ η.app (op B.obj) (𝟙 B.obj) := by
  have h := congrArg (fun t => ModuleCat.Hom.hom t (𝟙 B.obj)) (η.naturality g.op)
  change η.app (op X) (g ≫ 𝟙 B.obj) = _ at h
  rwa [comp_id] at h

/-- Evaluation at the identity recovers the underlying intertwiner. -/
def yonedaPreimage : B ⟶ D :=
  ⟨η.app (op B.obj) (𝟙 B.obj), fun a => by
    rw [← yoneda_app]
    have h := map_smul (η.app (op B.obj)).hom a (show ((yoneda S C).obj B).obj (op B.obj) from 𝟙 B.obj)
    change η.app (op B.obj) (𝟙 B.obj ≫ (B.ρ a).asHom) = _ at h
    rw [id_comp] at h
    exact h⟩

variable (S C)

def yonedaFullyFaithful : (yoneda S C).FullyFaithful where
  preimage η := yonedaPreimage η
  map_preimage η := NatTrans.ext (funext fun X =>
    ModuleCat.hom_ext (LinearMap.ext fun g => (yoneda_app η X.unop g).symm))
  preimage_map f := ModuleObjects.ext (id_comp (hom f))

/-- Contravariant Watts, on objects and all natural transformations. -/
def contravariantEquivalence [HasLimits Cᵒᵖ] [WellPowered.{u} Cᵒᵖ] [HasSeparator C]
    [HasZeroObject C] :
    ModuleObjects ℤ S C ≌ (continuousProperty S Cᵒᵖ).FullSubcategory := by
  let J := (continuousProperty S Cᵒᵖ).lift (yoneda S C)
    (fun B => homTo_continuous B.obj B.ρ.toRingHom)
  have := (yonedaFullyFaithful S C).full
  have := (yonedaFullyFaithful S C).faithful
  have : J.EssSurj := ⟨fun G => by
    obtain ⟨B,ρ,⟨e⟩⟩ := (homTo_iff G.obj).mp G.property
    exact ⟨withAction B ρ, ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩
  have : J.IsEquivalence := {}
  exact J.asEquivalence

end CatLib.Watts
