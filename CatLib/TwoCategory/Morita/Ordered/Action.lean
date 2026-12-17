/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:11:15 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Ordered
public import CatLib.TwoCategory.Biequivalence
public import Mathlib.Order.Hom.Basic

/-! # Right module 2-categories over an ordered monoid

The action is a pseudofunctor between locally discrete bicategories. In
this model, an invertible comparison of objects is an equality. All
coherence diagrams commute by thinness. Actions on the external category
of left modules use multiplication on the right.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {X Y Z W : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [PartialOrder W]
    {a b c d : P}

/-- Right action in partially ordered sets with monotone maps. -/
structure RightAction (P X : Type*) [PartialOrder P] [Monoid P] [PartialOrder X] where
  /-- Act by an element of the ordered monoid. -/
  act : X → P → X
  mono : ∀ {x y p q}, x ≤ y → p ≤ q → act x p ≤ act y q
  assoc : ∀ x p q, act (act x p) q = act x (p * q)
  unit : ∀ x, act x 1 = x

namespace RightAction
variable (R : RightAction P X) (T : RightAction P Y) (U : RightAction P Z)

local instance thin : Quiver.IsThin (LocallyDiscrete X) := fun _ _ =>
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- The action on objects extends to all three levels. -/
def action : LocallyDiscrete X × LocallyDiscrete P ⥤ᵖ LocallyDiscrete X where
  obj p := ⟨R.act p.1.as p.2.as⟩
  map f := ⟨homOfLE (R.mono (leOfHom f.1.as) (leOfHom f.2.as))⟩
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

/-- Equivariant functors, ordered by the existence of a transformation. -/
abbrev Maps := {F : X →o Y // ∀ x p, F (R.act x p) = T.act (F x) p}

/-- Identity module functor. -/
def identity : R.Maps R := ⟨OrderHom.id, fun _ _ => rfl⟩

variable {R T U}
/-- First apply `F`, then `G`. -/
def thenMap (F : R.Maps T) (G : T.Maps U) : R.Maps U :=
  ⟨G.val.comp F.val, fun x p => by
    change G.val (F.val (R.act x p)) = U.act (G.val (F.val x)) p
    rw [F.property, G.property]⟩

/-- The regular right action on the ambient category. -/
def regular (P : Type*) [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P] :
    RightAction P P where
  act := (· * ·)
  mono := mul_le_mul'
  assoc := mul_assoc
  unit := mul_one

end RightAction

variable (S : Gray.Algebra (gray P) ⟨a⟩)

include S in
theorem unit_le : 1 ≤ a := leOfHom S.one.as

include S in
theorem idem : a * a = a :=
  le_antisymm (leOfHom S.mul.as) <| (one_mul a).symm.le.trans (mul_le_mul' (unit_le S) le_rfl)

variable {S}
@[ext] theorem module_ext {M N : Module S} (e : M.obj = N.obj) : M = N := by
  obtain ⟨x, f, α, l, _, _⟩ := M
  obtain ⟨y, g, β, r, _, _⟩ := N
  obtain rfl : x = y := e
  obtain rfl : f = g := Discrete.ext (Subsingleton.elim _ _)
  obtain rfl : α = β := Iso.ext (Subsingleton.elim _ _)
  obtain rfl : l = r := Iso.ext (Subsingleton.elim _ _)
  rfl

instance : PartialOrder (Module S) :=
  PartialOrder.lift Module.obj fun _ _ => module_ext

theorem fixed (M : Module S) : a * M.obj = M.obj :=
  le_antisymm (leOfHom M.act.act.as) <|
    (one_mul M.obj).symm.le.trans (mul_le_mul' (unit_le S) le_rfl)

variable (S)
/-- The regular module with its multiplication action. -/
def regular : Module S := ⟨a, action S (idem S).le⟩

/-- The external right action on internal left modules. -/
def modules : RightAction P (Module S) where
  act M p := ⟨M.obj * p, action S (by rw [← mul_assoc, fixed])⟩
  mono h k := mul_le_mul' h k
  assoc M p q := module_ext (mul_assoc M.obj p q)
  unit M := module_ext (mul_one M.obj)

@[simp] theorem modules_obj (M : Module S) (p : P) :
    ((modules S).act M p).obj = M.obj * p := rfl

theorem cyclic (M : Module S) : (modules S).act (regular S) M.obj = M :=
  module_ext (fixed M)

end CatLib.TwoCategory.Gray.Ordered
