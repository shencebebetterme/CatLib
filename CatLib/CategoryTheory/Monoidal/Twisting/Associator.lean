/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:49:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.FourInputs

/-! # The image of the quotient of two associativity constraints

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §§3–4.
With `Q = ψ ∘ ϕ⁻¹` for the paper's right-to-left associators, the long path
acts by faces 0, 2, 4 in that temporal order. For Mathlib's product
`(f * g).hom = g.hom ≫ f.hom`, this gives `d₄ * d₂ * d₀`. The reversed
products are obtained by taking inverse coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} [A.Coherent]

variable (A) in
/-- The equation in the quotient coordinates of §3. -/
def ThreeCycle (a : Aut (three A (𝟭 C))) : Prop :=
  face34 A a * face32 A a * face30 A a = face31 A a * face33 A a

/-- With right-to-left multiplication the displayed order in §4 applies to the inverse. -/
theorem threeCycle_inv_iff (a : Aut (three A (𝟭 C))) :
    ThreeCycle A a⁻¹ ↔ face30 A a * face32 A a * face34 A a = face33 A a * face31 A a := by
  unfold ThreeCycle
  simp only [map_inv, ← mul_inv_rev, inv_inj, mul_assoc]

/-- The quotient of two (paper-oriented) associators. -/
def associatorDiff (u v : Structures A) := diff u.val v.val

omit [A.Coherent] in
theorem associatorDiff_mul (u v w : Structures A) :
    associatorDiff v w * associatorDiff u v = associatorDiff u w := diff_mul _ _ _

omit [A.Coherent] in
theorem associatorDiff_injective (u : Structures A) :
    Function.Injective (associatorDiff u) :=
  (coordinates u.val).injective.comp Subtype.val_injective

theorem threeCycle_diff_iff (v : Constraint A) :
    ThreeCycle A (diff (original A).val v) ↔ Pentagon v := by
  have hl := longPath_diff v
  have hs := shortPath_diff v
  dsimp only at hl hs
  have h := (original A).property
  unfold Pentagon at h
  unfold ThreeCycle Pentagon
  rw [← hl, ← hs, h, diff_eq_iff]

/-- The associator obtained by twisting the original one. -/
def twisted (a : Aut (three A (𝟭 C))) : Constraint A := a.asIso.symm ≪≫ (original A).val

theorem threeCycle_iff (a : Aut (three A (𝟭 C))) :
    ThreeCycle A a ↔ Pentagon (twisted a) := by
  have h : diff (original A).val (twisted a) = a :=
    (coordinates (original A).val).right_inv a
  rw [← threeCycle_diff_iff, h]

variable (A)

/-- Davydov §4, the identification of associators with ternary cocycles. -/
def associatorEquiv : Structures A ≃ {a // ThreeCycle A a} where
  toFun v := ⟨associatorDiff (original A) v, (threeCycle_diff_iff _).mpr v.property⟩
  invFun a := ⟨twisted a.val, (threeCycle_iff _).mp a.property⟩
  left_inv v := Subtype.ext ((coordinates (original A).val).left_inv v.val)
  right_inv a := Subtype.ext ((coordinates (original A).val).right_inv a.val)

theorem associatorEquiv_apply (v : Structures A) :
    (associatorEquiv A v).val = associatorDiff (original A) v := rfl

end CatLib.Twisting
