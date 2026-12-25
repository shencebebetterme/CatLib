/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:19:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Expansion


/-! # Naturality with respect to all maps between free modules
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]

/-- Compatibility with the action of the coefficient ring on each object. -/
class PreservesScalars (H : ModuleObjects k K C ⥤ ModuleObjects k K D) : Prop where
  map_mul (X) (a : K) : H.map (mul X a) = mul (H.obj X) a

instance liftScalars (F : C ⥤ D) [F.Additive] [F.Linear k] :
    PreservesScalars (lift k K F) where
  map_mul _ _ := rfl

instance idScalars : PreservesScalars (𝟭 (ModuleObjects k K C)) where
  map_mul _ _ := rfl

instance compScalars {E : Type*} [Category* E] [Preadditive E] [Linear k E]
    (H : ModuleObjects k K C ⥤ ModuleObjects k K D) (G : ModuleObjects k K D ⥤ ModuleObjects k K E)
    [PreservesScalars H] [PreservesScalars G] : PreservesScalars (H ⋙ G) where
  map_mul X a := by rw [CategoryTheory.Functor.comp_map, PreservesScalars.map_mul,
    PreservesScalars.map_mul]; rfl

variable {H G : ModuleObjects k K C ⥤ ModuleObjects k K D}
  [H.Additive] [G.Additive] [PreservesScalars H] [PreservesScalars G]
  (t : extension k K C ⋙ H ⟶ extension k K C ⋙ G)

@[reassoc] theorem all_maps {X Y : C} (f : free X ⟶ free Y) :
    H.map f ≫ t.app Y = t.app X ≫ G.map f := by
  rw [expand k K f, H.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e (g : X ⟶ Y) :
      H.map ((extension k K C).map g) ≫ t.app Y =
        t.app X ≫ G.map ((extension k K C).map g) := t.naturality g
  rw [H.map_comp, G.map_comp, PreservesScalars.map_mul, PreservesScalars.map_mul, assoc]
  erw [mul_commutes, ← assoc, e, assoc]
  rfl

variable (X : ModuleObjects k K C)

theorem coequalizes :
    H.map ((extension k K C).map (hom (π X))) ≫ (t.app X.obj ≫ G.map (π X)) =
      H.map (π (free X.obj)) ≫ (t.app X.obj ≫ G.map (π X)) := by
  erw [all_maps_assoc, all_maps_assoc, ← G.map_comp, ← G.map_comp, natural]

end CatLib.ModuleObjects.Density
