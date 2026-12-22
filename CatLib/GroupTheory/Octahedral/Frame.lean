/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:41:09 +08:00
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Sylow

/-! # A transitive action on six points with a regular four-point suborbit -/

@[expose] public section
noncomputable section
namespace CatLib.Octahedral
open MulAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G X : Type*} [Group G] [MulAction G X]

/-- The point stabilizer fixes a second point and acts regularly on the others. -/
structure Frame (G : Type*) [Group G] {X : Type*} [MulAction G X] (x y u : X) : Prop where
  card : Nat.card (stabilizer G x) = 4
  square : ∀ g : stabilizer G x, g^2=1
  xy : x ≠ y
  ux : u ≠ x
  uy : u ≠ y
  opposite : ∀ g : G, g • x = x → g • y = y
  free : ∀ g : G, g • x = x → g • u = u → g = 1
  full : ∀ a : X, a ≠ x → a ≠ y → ∃ g : G, g • x = x ∧ g • u = a

namespace Frame
variable {x y u : X} (h : Frame G x y u)
local notation "H" => stabilizer G x
include h

theorem regular (a : X) (ax : a ≠ x) (ay : a ≠ y) (g : G)
    (gx : g • x=x) (ga : g • a=a) : g=1 := by
  obtain ⟨v,vx,rfl⟩ := h.full a ax ay
  have e := h.free (v⁻¹*g*v) (by rw [mul_smul,mul_smul,vx,gx,inv_smul_eq_iff,vx])
    (by rw [mul_smul,mul_smul,ga,inv_smul_smul])
  exact mul_left_cancel (a := v⁻¹) (mul_right_cancel (b := v) (e.trans (by simp)))

theorem injective {a : X} (ax : a ≠ x) (ay : a ≠ y) :
    Function.Injective (fun g : H => g.val • a) := by
  intro g t e
  have p := h.regular a ax ay (t.val⁻¹*g.val)
    ((stabilizer G x).mul_mem ((stabilizer G x).inv_mem t.property) g.property)
    (by rw [mul_smul,show g.val • a=t.val • a from e,inv_smul_smul])
  exact Subtype.ext (inv_mul_eq_one.mp p).symm

theorem six : Nat.card X = 6 := by
  let f : Bool ⊕ (H) → X := Sum.elim (fun b => if b then y else x) (fun g => g.val • u)
  have a (g : H) : g.val • u ≠ x := fun e =>
    h.ux (MulAction.injective g.val (e.trans (show g.val • x=x from g.property).symm))
  have b (g : H) : g.val • u ≠ y := fun e =>
    h.uy (MulAction.injective g.val (e.trans (h.opposite _ g.property).symm))
  have bij : Function.Bijective f := by
    constructor
    · rintro ((_ | _) | g) ((_ | _) | t) e
      · rfl
      · exact (h.xy e).elim
      · exact (a t e.symm).elim
      · exact (h.xy e.symm).elim
      · rfl
      · exact (b t e.symm).elim
      · exact (a g e).elim
      · exact (b g e).elim
      · exact congrArg Sum.inr (h.injective h.ux h.uy e)
    · intro w
      by_cases p : w=x
      · exact ⟨.inl false,p.symm⟩
      by_cases q : w=y
      · exact ⟨.inl true,q.symm⟩
      obtain ⟨g,t,e⟩ := h.full w p q
      exact ⟨.inr ⟨g,t⟩,e⟩
  have := Nat.finite_of_card_ne_zero (show Nat.card (H) ≠ 0 by rw [h.card]; decide)
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sum,h.card]
  simp

variable [IsPretransitive G X]
theorem order : Nat.card G = 24 := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by rw [h.six]; decide)
  have := Nat.finite_of_card_ne_zero (show Nat.card (H) ≠ 0 by rw [h.card]; decide)
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup G x),Nat.card_prod,h.card,orbit_eq_univ,
    Nat.card_congr (Equiv.Set.univ X),h.six]

end Frame
end CatLib.Octahedral