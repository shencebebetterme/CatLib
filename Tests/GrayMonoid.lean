/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:21:44 +08:00
-/
import CatLib.TwoCategory.Gray.Ordered
import CatLib.TwoCategory.Gray.Actions
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.TypeTags

/-! Gray monoids, braidings at the unit and duals in ordered examples. -/

open CategoryTheory CatLib.TwoCategory.Gray

section
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] (G : MonoidStructure B)

example : BraidedCategory (EndMonoidal G.unit) := G.braided

example (X : B) : G.tensor.obj (G.unit,X) = G.tensor.obj (X,G.unit) :=
  (G.left_obj X).trans (G.right_obj X).symm

example {X Y : B} (D : G.DualPair X Y) : G.zig D.ev D.coev ≅ 𝟙 X := D.zigIso

example (X : B) {U V W : B} (f : U ⟶ V) (g : V ⟶ W) :
    G.map (𝟙 X) (f ≫ g) = G.map (𝟙 X) f ≫ G.map (𝟙 X) g :=
  (G.tensoringLeft X).map_comp f g

example (X : B) {U V W : B} (f : U ⟶ V) (g : V ⟶ W) :
    G.map (f ≫ g) (𝟙 X) = G.map f (𝟙 X) ≫ G.map g (𝟙 X) :=
  (G.tensoringRight X).map_comp f g

end

open Multiplicative

/-- Additive integers give a many-object example with nonidentity 1-cells and duals. -/
example : (Ordered.gray (Multiplicative ℤ)).HasDuals := Ordered.hasDuals _

example : Nonempty ((Ordered.gray (Multiplicative ℤ)).DualPair
    ⟨ofAdd 3⟩ ⟨ofAdd (-3)⟩) := by
  apply (Ordered.dualPair_iff_mul_eq_one _ _ _).mpr
  rfl

/-- The object 1 has no dual in the additive naturals. -/
example : ¬ (Ordered.gray (Multiplicative ℕ)).HasDuals := by
  intro h
  obtain ⟨y, hy⟩ := h.right ⟨ofAdd 1⟩
  have he := (Ordered.dualPair_iff_mul_eq_one _ _ y.as).mp hy
  change 1 + y.as.toAdd = 0 at he
  omega

#print axioms pair
#print axioms endUnit_monoidal
#print axioms MonoidStructure.unitTensor
#print axioms MonoidStructure.braided
#print axioms MonoidStructure.interchanger
#print axioms MonoidStructure.tensoringLeft
#print axioms MonoidStructure.tensoringRight
#print axioms MonoidStructure.dualOfInverse
#print axioms MonoidStructure.unitDual
#print axioms Ordered.gray
#print axioms Ordered.dualPair_iff
#print axioms Ordered.dual_unique
#print axioms Ordered.hasDuals
#print axioms Ordered.hasDuals_iff
