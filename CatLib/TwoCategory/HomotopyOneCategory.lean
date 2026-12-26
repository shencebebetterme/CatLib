/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The homotopy category of a bicategory.
-/
public import CatLib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses

@[expose] public section
/-! # The homotopy category of a bicategory -/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

/-- The homotopy category of a bicategory `B`: its objects are those of `B` and its morphisms are
the isomorphism classes of the 1-morphisms of `B`.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.46
See more: standard textbooks
Convention: only the type of objects, one for each object of the bicategory; the morphisms, which are the isomorphism classes of 1-morphisms, their identities and their composition are the category structure HomotopyOneCategory.category on this type. -/
structure HomotopyOneCategory (B : Type u) [Bicategory.{w, v} B] where
  /-- The object of the bicategory. -/
  as : B

namespace HomotopyOneCategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Isomorphism classes of 1-morphisms compose.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.46
See more: standard textbooks -/
instance category : Category.{v} (HomotopyOneCategory B) where
  Hom a b := Quotient (isIsomorphicSetoid (a.as ⟶ b.as))
  id a := ⟦𝟙 a.as⟧
  comp {a b c} := Quotient.map₂ (fun (f : a.as ⟶ b.as) (g : b.as ⟶ c.as) => f ≫ g)
    fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨whiskerRightIso e _ ≪≫ whiskerLeftIso _ e'⟩
  id_comp := Quotient.ind fun f => Quotient.sound ⟨λ_ f⟩
  comp_id := Quotient.ind fun f => Quotient.sound ⟨ρ_ f⟩
  assoc := Quotient.ind fun f => Quotient.ind fun g => Quotient.ind fun h =>
    Quotient.sound ⟨α_ f g h⟩

/-- The class of a 1-morphism. -/
def homMk {a b : B} (f : a ⟶ b) : (⟨a⟩ : HomotopyOneCategory B) ⟶ ⟨b⟩ :=
  Quotient.mk (isIsomorphicSetoid (a ⟶ b)) f

/-- Two 1-morphisms have one class when they are isomorphic. -/
theorem homMk_eq_iff {a b : B} {f g : a ⟶ b} : homMk f = homMk g ↔ Nonempty (f ≅ g) :=
  Quotient.eq (r := isIsomorphicSetoid (a ⟶ b))

end HomotopyOneCategory

end StatementNotions
