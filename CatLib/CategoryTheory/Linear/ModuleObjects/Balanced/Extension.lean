/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:08:21 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.FreeLeft
public import CatLib.CategoryTheory.Linear.ModuleObjects.Change


/-! # Extension to free module objects and its generators
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable (k K C) in
/-- The free functor with a transparent underlying object. -/
abbrev extension : C ⥤ ModuleObjects k K C where
  obj := free
  map := (p k K).free C |>.map
  map_id := ((p k K).free C).map_id
  map_comp := ((p k K).free C).map_comp

variable (k K C) in
def adj : extension k K C ⊣ forget k K C := (p k K).adjunction C

variable (k K) {X Y : C}

@[reassoc] theorem gen_map (f : X ⟶ Y) :
    gen k K X ≫ hom ((extension k K C).map f) = f ≫ gen k K Y :=
  (p k K).ι_map f 1

@[reassoc] theorem ι_map (f : X ⟶ Y) (a : K) :
    (p k K).ι X a ≫ hom ((extension k K C).map f) = f ≫ (p k K).ι Y a :=
  (p k K).ι_map f a

instance extension_additive : (extension k K C).Additive where
  map_add := by
    intro X Y f g
    apply ext
    apply (p k K).hom_ext
    intro a
    rw [ι_map, hom_add, Preadditive.comp_add, ι_map, ι_map, Preadditive.add_comp]

instance extension_linear : (extension k K C).Linear k where
  map_smul := by
    intro X Y f r
    apply ext
    apply (p k K).hom_ext
    intro a
    rw [ι_map, hom_smul, Linear.comp_smul, ι_map, Linear.smul_comp]

theorem unit_eq (X : C) : (adj k K C).unit.app X = gen k K X := comp_id _

theorem adj_apply {M : ModuleObjects k K C} (f : (extension k K C).obj X ⟶ M) :
    (adj k K C).homEquiv X M f = gen k K X ≫ hom f := by
  rw [Adjunction.homEquiv_unit, unit_eq]
  rfl

variable {k K}
theorem free_ext {M : ModuleObjects k K C} {f g : free X ⟶ M}
    (h : gen k K X ≫ hom f = gen k K X ≫ hom g) : f = g :=
  ((p k K).freeHom X M).injective h

@[reassoc] theorem gen_ρ {M : ModuleObjects k K C} (f : free X ⟶ M) (a : K) :
    gen k K X ≫ hom f ≫ (M.ρ a).asHom = (p k K).ι X a ≫ hom f :=
  (p k K).ι_hom f a

end CatLib.ModuleObjects.Balanced
