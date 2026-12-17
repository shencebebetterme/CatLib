/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:49 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Comparison

/-! # Double centralizer of a generating ordered module

Suppose the regular right module is a retract of `X`. Then every monotone
self-map commuting with all equivariant endomorphisms of `X` is right
translation by a unique element of the original monoid. Evaluation at
the chosen lift of the unit followed by projection computes this element.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [PartialOrder P] [Monoid P]
    {X : Type*} [PartialOrder X]

namespace RightAction
variable (R : RightAction P X)

/-- The centralizer of the dual action of the equivariant endomorphisms. -/
abbrev Centralizer :=
  {g : X →o X // ∀ (f : R.Maps R) x, g (f.val x) = f.val (g x)}

/-- Translation on the right commutes with the action of the dual. -/
def translate (p : P) : R.Centralizer :=
  ⟨⟨fun x => R.act x p, fun _ _ h => R.mono h le_rfl⟩, fun f x => (f.property x p).symm⟩

variable {R}

/-- Diagrammatic composition on the double centralizer. -/
def multiply (f g : R.Centralizer) : R.Centralizer :=
  ⟨g.val.comp f.val, fun h x => by
    change g.val (f.val (h.val x)) = h.val (g.val (f.val x))
    rw [f.property, g.property]⟩

@[simp] theorem translate_one : (R.translate 1).val = OrderHom.id :=
  OrderHom.ext _ _ (funext R.unit)

@[simp] theorem translate_mul (p q : P) :
    R.translate (p * q) = multiply (R.translate p) (R.translate q) :=
  Subtype.ext (OrderHom.ext _ _ (funext fun x => (R.assoc x p q).symm))

variable [MulLeftMono P] [MulRightMono P]

/-- The rank-one operators obtained by translating a fixed object by
the result of a projection onto the regular module. -/
def rankOne (π : R.Maps (regular P)) (x : X) : R.Maps R :=
  ⟨⟨fun y => R.act x (π.val y), fun _ _ h => R.mono le_rfl (π.val.monotone h)⟩,
    fun y p => by
      change R.act x (π.val (R.act y p)) = R.act (R.act x (π.val y)) p
      rw [π.property, R.assoc]
      rfl⟩

variable (π : R.Maps (regular P)) (u : X) (h : π.val u = 1)

include h in
theorem projection_translate (p : P) : π.val ((R.translate p).val u) = p := by
  change π.val (R.act u p) = p
  rw [π.property, h]
  exact one_mul p

include h in
theorem centralizer_formula (g : R.Centralizer) (x : X) :
    R.act x (π.val (g.val u)) = g.val x := by
  have e : (rankOne π x).val u = x :=
    (congrArg (R.act x) h).trans (R.unit x)
  exact (g.property (rankOne π x) u).symm.trans (congrArg g.val e)

/-- The centralizer of the dual action is precisely the original monoid,
including its order. `translate_mul` identifies the multiplications. -/
def doubleCentralizer (h : π.val u = 1) : P ≃o R.Centralizer where
  toFun := R.translate
  invFun := fun g => π.val (g.val u)
  left_inv := projection_translate π u h
  right_inv g := Subtype.ext (OrderHom.ext _ _ (funext (centralizer_formula π u h g)))
  map_rel_iff' := by
    intro p q
    change R.translate p ≤ R.translate q ↔ p ≤ q
    refine ⟨fun e => ?_, fun e x => R.mono le_rfl e⟩
    simpa only [projection_translate π u h] using
      π.val.monotone (show (R.translate p).val u ≤ (R.translate q).val u from e u)

/-- In particular the regular module always satisfies the theorem. -/
def regularDoubleCentralizer (P : Type*) [PartialOrder P] [Monoid P]
    [MulLeftMono P] [MulRightMono P] : P ≃o (regular P).Centralizer :=
  doubleCentralizer (regular P).identity 1 rfl

end RightAction
end CatLib.TwoCategory.Gray.Ordered
