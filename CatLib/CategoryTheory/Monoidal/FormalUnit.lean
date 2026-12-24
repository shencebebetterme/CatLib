/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:16:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SaavedraUnit

/-! # Freely adjoining a tensor unit to a category with multiplication

Add an isolated object `one` and extend multiplication strictly at it.
Pentagon and symmetry arguments in a category without a unit can then be
transported to a monoidal category without changing the original hom sets.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u v

/-- One fresh isolated object. -/
inductive FormalUnit (C : Type u) where
  | one
  | of (x : C)

namespace FormalUnit
variable {C : Type u} [Category.{v} C]

/-- No new morphisms except the identity of the formal unit. -/
inductive ExtensionHom : FormalUnit C → FormalUnit C → Type (max u v)
  | one : ExtensionHom .one .one
  | of {x y : C} (f : x ⟶ y) : ExtensionHom (.of x) (.of y)

namespace ExtensionHom

def id : (x : FormalUnit C) → ExtensionHom x x
  | .one => .one
  | .of x => .of (𝟙 x)

def comp : {x y z : FormalUnit C} → ExtensionHom x y → ExtensionHom y z → ExtensionHom x z
  | _, _, _, .one, .one => .one
  | _, _, _, .of f, .of g => .of (f ≫ g)

end ExtensionHom

instance : Category (FormalUnit C) where
  Hom := ExtensionHom
  id := ExtensionHom.id
  comp := ExtensionHom.comp
  id_comp f := by cases f <;> simp [ExtensionHom.id, ExtensionHom.comp]
  comp_id f := by cases f <;> simp [ExtensionHom.id, ExtensionHom.comp]
  assoc f g h := by cases f <;> cases g <;> cases h <;> simp [ExtensionHom.comp]

variable {x y z : C}

@[simp] theorem id_of (x : C) : (𝟙 (of x) : of x ⟶ of x) = ExtensionHom.of (𝟙 x) := rfl
@[simp] theorem of_comp (f : x ⟶ y) (g : y ⟶ z) :
    CategoryStruct.comp (X := of x) (Y := of y) (Z := of z) (ExtensionHom.of f) (ExtensionHom.of g) =
      ExtensionHom.of (f ≫ g) := rfl

/-- Include the original category. -/
def inclusion (C : Type u) [Category.{v} C] : C ⥤ FormalUnit C where
  obj := of
  map := ExtensionHom.of

/-- The inclusion is fully faithful by construction. -/
def fullyFaithful (C : Type u) [Category.{v} C] : (inclusion C).FullyFaithful where
  preimage f := by cases f with | of f => exact f
  map_preimage f := by cases f; rfl
  preimage_map f := rfl

variable (A : TensorReassociation C)

/-- Multiply two objects with `one` a strict unit. -/
def tensor : FormalUnit C → FormalUnit C → FormalUnit C
  | .one, y => y
  | .of x, .one => .of x
  | .of x, .of y => .of (A.tensor x y)

/-- The extended bifunctor on arrows. -/
def map : {x x' y y' : FormalUnit C} → (x ⟶ x') → (y ⟶ y') → (tensor A x y ⟶ tensor A x' y')
  | _, _, _, _, .one, .one => .one
  | _, _, _, _, .of f, .one => .of f
  | _, _, _, _, .one, .of g => .of g
  | _, _, _, _, .of f, .of g => .of (A.map f g)

/-- Only triples entirely in the old category have a nontrivial associator. -/
def reassociate (i : ∀ X Y Z, IsIso (A.α X Y Z)) :
    (x y z : FormalUnit C) → tensor A (tensor A x y) z ≅ tensor A x (tensor A y z)
  | .one, _, _ => Iso.refl _
  | .of _, .one, _ => Iso.refl _
  | .of _, .of _, .one => Iso.refl _
  | .of x, .of y, .of z => by
      have := i x y z
      exact (inclusion C).mapIso (asIso (A.α x y z))

/-- No pentagon hypothesis is needed to extend the natural associator. -/
def extend (i : ∀ X Y Z, IsIso (A.α X Y Z)) : TensorReassociation (FormalUnit C) where
  tensor := tensor A
  map := map A
  map_id X Y := by
    cases X <;> cases Y <;> first | rfl | exact congrArg ExtensionHom.of (A.map_id _ _)
  map_comp f g p q := by
    cases f <;> cases g <;> cases p <;> cases q <;>
      first | rfl | exact congrArg ExtensionHom.of (A.map_comp _ _ _ _)
  α X Y Z := (reassociate A i X Y Z).hom
  naturality f g h := by
    cases f <;> cases g <;> cases h <;>
      first | rfl | exact congrArg ExtensionHom.of (A.naturality _ _ _) |
        exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identity maps are the unitors. -/
def constraints (i : ∀ X Y Z, IsIso (A.α X Y Z)) : (extend A i).LR one where
  left := NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; cases f <;> simp [extend, map,
    TensorReassociation.tensorLeft, TensorReassociation.left, show 𝟙 (one : FormalUnit C) =
      ExtensionHom.one from rfl])
  right := NatIso.ofComponents (fun X => by cases X <;> exact Iso.refl _)
    (by intro X Y f; cases f <;> first | rfl | exact (Category.comp_id _).trans (Category.id_comp _).symm)
  triangle X Y := by
    cases X <;> cases Y <;>
      first | rfl | exact congrArg ExtensionHom.of (Category.id_comp _)

variable [A.Coherent]

/-- Only the old pentagons need checking. -/
instance coherent :
    (extend A TensorReassociation.Coherent.iso).Coherent where
  iso X Y Z := (reassociate A _ X Y Z).isIso_hom
  pent Z W X Y := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      simp only [TensorReassociation.left, TensorReassociation.right, extend,
        reassociate, tensor, inclusion, Functor.mapIso_hom, asIso_hom, Iso.refl_hom,
        id_of, show 𝟙 (one : FormalUnit C) = ExtensionHom.one from rfl, map, of_comp,
        A.map_id, Category.comp_id, Category.id_comp] <;> try rfl
    exact congrArg ExtensionHom.of (TensorReassociation.Coherent.pent (A := A) _ _ _ _)

/-- The monoidal structure adjoining the new unit. -/
@[instance_reducible] def monoidal : MonoidalCategory (FormalUnit C) :=
  (constraints A TensorReassociation.Coherent.iso).monoidal

/-- Tensorators of the inclusion can be chosen to be identities. -/
def inclusionComparison :
    A.Comparison (extend A TensorReassociation.Coherent.iso) (inclusion C) where
  μ _ _ := Iso.refl _
  natural _ _ := by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
  assoc X Y Z := by
    simp only [Iso.refl_hom, TensorReassociation.left, TensorReassociation.right,
      TensorReassociation.map_id, Category.id_comp, Category.comp_id]
    rfl

end FormalUnit
end CatLib
