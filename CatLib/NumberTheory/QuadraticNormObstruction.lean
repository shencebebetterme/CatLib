/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:58:19 +08:00
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! # Elementary obstructions to a prime being a quadratic norm

The homogeneous norm equation can be tested modulo the proposed prime.
When the discriminant is a multiple of that prime, first cancel one
factor and use the residual equation with the opposite sign.
-/

@[expose] public section
namespace CatLib.QuadraticCharacter

private theorem norm_descent {c p : ℕ} (hp : p.Prime)
    (step : ∀ a b z : ℕ, a^2 = c*b^2 + p*z^2 → p ∣ a ∧ p ∣ b ∧ p ∣ z)
    {a b z : ℕ} (pos : 0 < z) (eq : a^2 = c*b^2 + p*z^2) : False := by
  induction z using Nat.strong_induction_on generalizing a b with
  | h z ih =>
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨t,rfl⟩⟩ := step a b z eq
    have h := (Nat.mul_pos_iff_of_pos_left hp.pos).mp pos
    refine ih t (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt h)
      (a := x) (b := y) h ?_
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    calc
      _ = (p*x)^2 := by ring
      _ = _ := eq
      _ = _ := by ring

/-- An inert prime is not represented by the rational norm form. -/
theorem norm_inert {c p : ℕ} (hp : p.Prime)
    (test : ∀ x y : ZMod p, x^2 = (c : ZMod p) * y^2 → x = 0 ∧ y = 0)
    {a b z : ℕ} (pos : 0 < z) (eq : a^2 = c*b^2 + p*z^2) : False := by
  refine norm_descent hp (fun a b z h => ?_) pos eq
  have t := congrArg (Nat.cast : ℕ → ZMod p) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self,zero_mul,add_zero] at t
  obtain ⟨ha,hb⟩ := test _ _ t
  rw [ZMod.natCast_eq_zero_iff] at ha hb
  refine ⟨ha,hb,hp.dvd_of_dvd_pow (n := 2) ?_⟩
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  have e : p*x^2 = p*(c*y^2) + z^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = (p*x)^2 := by ring
      _ = _ := h
      _ = _ := by ring
  exact (Nat.dvd_add_iff_right (dvd_mul_right p (c*y^2))).mpr (e ▸ dvd_mul_right p _)

/-- A ramified prime fails the norm equation when the divided residual
form has no nontrivial zero. -/
theorem norm_ramified {c p : ℕ} (hp : p.Prime)
    (test : ∀ y z : ZMod p, 0 = (c : ZMod p)*y^2 + z^2 → y = 0 ∧ z = 0)
    {a b z : ℕ} (pos : 0 < z) (eq : a^2 = (p*c)*b^2 + p*z^2) : False := by
  refine norm_descent hp (fun a b z h => ?_) pos eq
  have ha : p ∣ a := hp.dvd_of_dvd_pow
    (show p ∣ a^2 by rw [h]; exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right p _) _) (dvd_mul_right p _))
  refine ⟨ha,?_⟩
  obtain ⟨x,rfl⟩ := ha
  have e : p*x^2 = c*b^2 + z^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = (p*x)^2 := by ring
      _ = _ := h
      _ = _ := by ring
  have t := congrArg (Nat.cast : ℕ → ZMod p) e
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self,zero_mul] at t
  simpa only [ZMod.natCast_eq_zero_iff] using test _ _ t

end CatLib.QuadraticCharacter
