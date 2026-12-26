/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite tensor categories and bimodule categories in the next universe.
-/
public import CatLib.TensorCategory.Equivalence.Linear
public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

@[expose] public section
/-! # Small finite tensor categories in the next universe -/

universe w v

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]

attribute [local instance] uliftCategory

section Category

variable {C : Type v} [Category.{v} C]

/-- The additive structure of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftPreadditive [Preadditive C] : Preadditive (ULift.{v + 1} C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.down ⟶ Y.down))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := C) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := C) _ _ _ f g g'

attribute [local instance] uliftPreadditive

/-- The linear structure of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftLinear [Preadditive C] [Linear k C] : Linear k (ULift.{v + 1} C) where
  homModule X Y := inferInstanceAs (Module k (X.down ⟶ Y.down))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := C) _ _ _ f r g

/-- An isomorphism read in the copy of a category. -/
def uliftIso {X Y : ULift.{v + 1} C} (e : X.down ≅ Y.down) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The monoidal structure of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftMonoidal [MonoidalCategory C] : MonoidalCategory (ULift.{v + 1} C) where
  tensorObj X Y := ⟨X.down ⊗ Y.down⟩
  whiskerLeft X _ _ f := X.down ◁ f
  whiskerRight f Z := MonoidalCategoryStruct.whiskerRight (C := C) f Z.down
  tensorHom f g := f ⊗ₘ g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := uliftIso (α_ X.down Y.down Z.down)
  leftUnitor X := uliftIso (λ_ X.down)
  rightUnitor X := uliftIso (ρ_ X.down)
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := C) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id X.down Y.down
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id X.down Y.down
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight X.down Y.down
  associator_naturality f g h := MonoidalCategory.associator_naturality (C := C) f g h
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality (C := C) f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality (C := C) f
  pentagon X Y Z W := MonoidalCategory.pentagon X.down Y.down Z.down W.down
  triangle X Y := MonoidalCategory.triangle X.down Y.down

end Category

end CatLib.TensorCategory
