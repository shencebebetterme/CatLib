/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:20:21 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Monoid
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Preorder

/-! # A family of many-object Gray monoids

A preordered monoid with monotone left and right multiplication
produces a strict tensor on the locally discrete bicategory of its
preorder. The 1-cells are inequalities. The right duality criterion
is `x * y ≤ 1` and `1 ≤ y * x`. In particular all ordered groups
give examples with object duals. The 2-cells here are discrete.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray

open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false

/-- Equality of pseudofunctors into a bicategory with at most one
1-cell and at most one 2-cell of any given type reduces to equality
of the object maps. -/
theorem pseudofunctor_ext_of_thin {A B : Type*} [Bicategory A] [Bicategory B]
    [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]
    {F G : A ⥤ᵖ B} (h : ∀ X, F.obj X = G.obj X) : F = G := by
  obtain ⟨⟨⟨⟨P, f⟩, s⟩, _, _⟩, i, m, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Q, g⟩, t⟩, j₁, j₂⟩, j, n, _, _, _, _, _⟩ := G
  obtain rfl : P = Q := funext h
  obtain rfl : @f = @g := by funext; exact Subsingleton.elim _ _
  obtain rfl : @s = @t := by funext; exact Subsingleton.elim _ _
  obtain rfl : i = j := by funext; exact Iso.ext (Subsingleton.elim _ _)
  obtain rfl : @m = @n := by funext; exact Iso.ext (Subsingleton.elim _ _)
  rfl

namespace Ordered

variable (P : Type*) [Preorder P] [Monoid P] [MulLeftMono P] [MulRightMono P]

local instance thin : Quiver.IsThin (LocallyDiscrete P) := fun _ _ =>
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- Tensor 1-cells by monotone multiplication. -/
def tensor : LocallyDiscrete P × LocallyDiscrete P ⥤ᵖ LocallyDiscrete P where
  obj p := ⟨p.1.as * p.2.as⟩
  map f := ⟨homOfLE (mul_le_mul' (leOfHom f.1.as) (leOfHom f.2.as))⟩
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId _ := eqToIso (Subsingleton.elim _ _)
  mapComp _ _ := eqToIso (Subsingleton.elim _ _)
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- A preordered monoid as a Gray monoid, with nonidentity 1-cells
whenever distinct objects are comparable. -/
def gray : MonoidStructure (LocallyDiscrete P) where
  unit := ⟨1⟩
  tensor := tensor P
  cubical := {
    normal := fun _ => ⟨_, rfl⟩
    fst := fun _ _ _ => ⟨_, rfl⟩
    snd := fun _ _ _ => ⟨_, rfl⟩ }
  assoc := pseudofunctor_ext_of_thin fun Q =>
    LocallyDiscrete.ext (mul_assoc Q.1.1.as Q.1.2.as Q.2.as)
  left := pseudofunctor_ext_of_thin fun X => LocallyDiscrete.ext (one_mul X.as)
  right := pseudofunctor_ext_of_thin fun X => LocallyDiscrete.ext (mul_one X.as)

/-- The zigzags are automatic once the two inequalities supply the
evaluation and coevaluation arrows. -/
theorem dualPair_iff (x y : P) :
    Nonempty ((gray P).DualPair ⟨x⟩ ⟨y⟩) ↔ x * y ≤ 1 ∧ 1 ≤ y * x := by
  constructor
  · rintro ⟨D⟩
    exact ⟨leOfHom D.ev.as, leOfHom D.coev.as⟩
  · rintro ⟨h, k⟩
    exact ⟨{
      ev := ⟨homOfLE h⟩
      coev := ⟨homOfLE k⟩
      zigIso := eqToIso (Subsingleton.elim _ _)
      zagIso := eqToIso (Subsingleton.elim _ _) }⟩

/-- In an ordered group, inversion gives both left and right duals. -/
theorem hasDuals (K : Type*) [Preorder K] [Group K] [MulLeftMono K] [MulRightMono K] :
    (gray K).HasDuals where
  right X := ⟨⟨X.as⁻¹⟩, ⟨(gray K).dualOfInverse
    (LocallyDiscrete.ext (mul_inv_cancel X.as)) (LocallyDiscrete.ext (inv_mul_cancel X.as))⟩⟩
  left X := ⟨⟨X.as⁻¹⟩, ⟨(gray K).dualOfInverse
    (LocallyDiscrete.ext (inv_mul_cancel X.as)) (LocallyDiscrete.ext (mul_inv_cancel X.as))⟩⟩

/-- Comparing two right duals uses one evaluation and one coevaluation. -/
theorem dual_le {x y z : P} (h : Nonempty ((gray P).DualPair ⟨x⟩ ⟨y⟩))
    (k : Nonempty ((gray P).DualPair ⟨x⟩ ⟨z⟩)) : y ≤ z := by
  calc
    y = 1 * y := (one_mul _).symm
    _ ≤ z * x * y := mul_le_mul' ((dualPair_iff P x z).mp k).2 le_rfl
    _ = z * (x * y) := mul_assoc _ _ _
    _ ≤ z * 1 := mul_le_mul' le_rfl ((dualPair_iff P x y).mp h).1
    _ = z := mul_one _

/-- In a partial order the right dual object is unique on the nose. -/
theorem dual_unique {K : Type*} [PartialOrder K] [Monoid K] [MulLeftMono K] [MulRightMono K]
    {x y z : K} (h : Nonempty ((gray K).DualPair ⟨x⟩ ⟨y⟩))
    (k : Nonempty ((gray K).DualPair ⟨x⟩ ⟨z⟩)) : y = z :=
  le_antisymm (dual_le K h k) (dual_le K k h)

section

variable (K : Type*) [PartialOrder K] [CommMonoid K] [MulLeftMono K] [MulRightMono K]

/-- Commutativity forces both inequalities in the duality criterion to
be equalities. -/
theorem dualPair_iff_mul_eq_one (x y : K) :
    Nonempty ((gray K).DualPair ⟨x⟩ ⟨y⟩) ↔ x * y = 1 := by
  rw [dualPair_iff, mul_comm y x, le_antisymm_iff]

/-- An ordered commutative monoid has object duals precisely when
every element is a unit. -/
theorem hasDuals_iff : (gray K).HasDuals ↔ ∀ x : K, IsUnit x := by
  constructor
  · intro D x
    obtain ⟨y, h⟩ := D.right ⟨x⟩
    exact isUnit_iff_exists_inv.mpr ⟨y.as, (dualPair_iff_mul_eq_one K x y.as).mp h⟩
  · intro H
    constructor
    · intro x
      obtain ⟨y, h⟩ := isUnit_iff_exists_inv.mp (H x.as)
      exact ⟨⟨y⟩, (dualPair_iff_mul_eq_one K x.as y).mpr h⟩
    · intro x
      obtain ⟨y, h⟩ := isUnit_iff_exists_inv'.mp (H x.as)
      exact ⟨⟨y⟩, (dualPair_iff_mul_eq_one K y x.as).mpr h⟩

end

end Ordered
end CatLib.TwoCategory.Gray
