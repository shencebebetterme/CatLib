/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:23:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import Mathlib.Algebra.Module.Submodule.Basic

/-! # Modules over a ground algebra in a linear category

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §5.
The action is an algebra homomorphism and morphisms are intertwiners.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An object of a linear category with an action of a ground algebra. -/
structure ModuleObjects (k K C : Type*) [CommRing k] [Ring K] [Algebra k K]
    [Category* C] [Preadditive C] [Linear k C] where
  obj : C
  ρ : K →ₐ[k] End obj

namespace ModuleObjects

variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D] {X Y Z : ModuleObjects k K C}

/-- The equivariance condition is linear. -/
def intertwiners (X Y : ModuleObjects k K C) : Submodule k (X.obj ⟶ Y.obj) where
  carrier := {f | ∀ a, (X.ρ a).asHom ≫ f = f ≫ (Y.ρ a).asHom}
  zero_mem' a := by simp
  add_mem' {f g} hf hg a := by rw [Preadditive.comp_add, Preadditive.add_comp, hf a, hg a]
  smul_mem' r f hf a := by rw [Linear.comp_smul, Linear.smul_comp, hf a]

instance : Category (ModuleObjects k K C) where
  Hom X Y := intertwiners X Y
  id X := ⟨𝟙 X.obj, fun a => by simp⟩
  comp f g := ⟨f.val ≫ g.val, fun a => by rw [← assoc, f.property a, assoc, g.property a, assoc]⟩
  id_comp f := Subtype.ext (id_comp _)
  comp_id f := Subtype.ext (comp_id _)
  assoc f g h := Subtype.ext (assoc _ _ _)

abbrev hom (f : X ⟶ Y) : X.obj ⟶ Y.obj := f.val

@[reassoc] theorem comm (f : X ⟶ Y) (a : K) :
    (X.ρ a).asHom ≫ hom f = hom f ≫ (Y.ρ a).asHom := f.property a

@[ext] theorem ext {f g : X ⟶ Y} (h : hom f = hom g) : f = g := Subtype.ext h

@[simp] theorem hom_id : hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp, reassoc] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    hom (f ≫ g) = hom f ≫ hom g := rfl

instance : Preadditive (ModuleObjects k K C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (intertwiners X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

instance : Linear k (ModuleObjects k K C) where
  homModule X Y := inferInstanceAs (Module k (intertwiners X Y))
  smul_comp _ _ _ r _ _ := Subtype.ext (Linear.smul_comp _ _ _ r _ _)
  comp_smul _ _ _ _ r _ := Subtype.ext (Linear.comp_smul _ _ _ _ r _)

@[simp] theorem hom_zero : hom (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem hom_add (f g : X ⟶ Y) : hom (f + g) = hom f + hom g := rfl

@[simp] theorem hom_smul (r : k) (f : X ⟶ Y) : hom (r • f) = r • hom f := rfl

variable (k K C)

/-- Forget the action. -/
def forget : ModuleObjects k K C ⥤ C where
  obj X := X.obj
  map := hom

instance : (forget k K C).Faithful where map_injective h := ext h

instance : (forget k K C).Additive where map_add := rfl

instance : (forget k K C).Linear k where map_smul _ _ := rfl

end ModuleObjects

end CatLib
