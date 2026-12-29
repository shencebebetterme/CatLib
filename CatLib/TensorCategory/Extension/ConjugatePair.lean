/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:17:20 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TwistedTwo


/-! # Contracting cocycles with an inverse pair

If conjugation preserves the pair of an element and its inverse, the
sum of the two insertion homotopies acts by the sum of the two actions
minus twice the identity. In particular it contracts the cochains when
the two actions sum to three times the identity. This applies to the
two rotations of the binary plane under its full symmetry group.
-/

@[expose] public section
namespace CatLib
set_option maxHeartbeats 850000

variable {G A : Type*} [Group G] [CommGroup A]

/-- Two sufficient conditions for coherent, unique lifts. The second
allows a common prime factor in the group and coefficient orders. -/
inductive TwistedAveraging [Fintype G] (ρ : G →* MulAut A) : Prop
  | power (p : ∃ n : ℕ, ∀ a : A, (a ^ Fintype.card G) ^ n = a)
  | pair (t : G) (stable : ∀ g : G, g⁻¹ * t * g = t ∨ g⁻¹ * t * g = t⁻¹)
      (sum : ∀ a : A, ρ t a * ρ t⁻¹ a = a ^ 3)

namespace TwistedAveraging
variable {ρ : G →* MulAut A}

private def shift (z a : G) := a⁻¹ * z * a

private theorem pass (z a : G) : z * a = a * shift z a := by simp [shift,← mul_assoc]

private theorem shift_mul (z a b : G) : shift z (a*b) = shift (shift z a) b := by
  simp [shift, mul_assoc]

private def insert₂ (j : G → G → A) (a z : G) := j z a / j a (shift z a)

private theorem insertion₂ {j : G → G → A} (h : IsTwistedTwoCocycle ρ j) (a b z : G) :
    ρ a (insert₂ j b (shift z a)) * insert₂ j a z * j a b =
      ρ z (j a b) * insert₂ j (a*b) z := by
  let u := shift z a
  let v := shift u b
  have e := h z a b
  have f := h a u b
  have g := h a b v
  rw [pass z a] at e
  rw [pass u b] at f
  rw [insert₂,insert₂,insert₂, shift_mul, map_div, div_mul_div_comm,
    div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff_mul_eq_mul]
  apply mul_right_cancel (b := j (a*u) b)
  calc
    _ = (j (a*b) v * j a b) * (j (a*u) b * j z a) * ρ a (j u b) := by
      dsimp [v,u]
      ac_rfl
    _ = _ := by
      rw [g,show j (a*u) b * j z a = _ from e]
      have t : j (a*u) b * j a u = ρ a (j u b) * j a (b*v) := f
      conv_rhs =>
        rw [mul_assoc, mul_assoc, mul_assoc, mul_comm (j a u), t]
      dsimp [v,u]
      ac_rfl

private def insert₃ (w : G → G → G → A) (a b z : G) :=
  w z a b * w a b (shift z (a*b)) / w a (shift z a) b

private theorem insertion₃ {w : G → G → G → A} (h : IsTwistedThreeCocycle ρ w) (a b c z : G) :
    ρ a (insert₃ w b c (shift z a)) * insert₃ w a (b*c) z * w a b c =
      ρ z (w a b c) * (insert₃ w (a*b) c z * insert₃ w a b z) := by
  let u := shift z a
  let v := shift u b
  let t := shift v c
  have e : w (a*u) b c * w z a (b*c) = w z a b * w z (a*b) c * ρ z (w a b c) := by
    simpa only [pass z a,u] using h z a b c
  have f : w (a*u) b c * w a u (b*c) = w a u b * w a (b*v) c * ρ a (w u b c) := by
    simpa only [pass u b,v] using h a u b c
  have g : w (a*b) v c * w a b (c*t) = w a b v * w a (b*v) c * ρ a (w b v c) := by
    simpa only [pass v c,t] using h a b v c
  have r := h a b c t
  simp only [insert₃, shift_mul, map_div, map_mul]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_mul_div_comm,
    ← mul_div_assoc, div_eq_div_iff_mul_eq_mul]
  apply mul_right_cancel (b := w a (b*v) c)
  calc
    _ = (w a u b * w a (b*v) c * ρ a (w u b c)) *
        (w a b c * w a (b*c) t * ρ a (w b c t)) *
        (w z a (b*c) * w (a*b) v c) := by
      dsimp [t,v,u]
      ac_rfl
    _ = (w (a*u) b c * w z a (b*c)) * (w (a*b) v c * w a b (c*t)) *
        (w a u (b*c) * w (a*b) c t) := by rw [← f,← r]; ac_rfl
    _ = _ := by
      rw [e,g]
      dsimp [t,v,u]
      ac_rfl

variable (t : G) (stable : ∀ g : G, g⁻¹ * t * g = t ∨ g⁻¹ * t * g = t⁻¹)
    (sum : ∀ x : A, ρ t x * ρ t⁻¹ x = x ^ 3)
include stable sum

private theorem pair_sum (a : G) (x : A) (f g l : G → A)
    (h : ∀ z, ρ a (f (shift z a)) * g z * x = ρ z x * l z) :
    x * (l t * l t⁻¹) = ρ a (f t * f t⁻¹) * (g t * g t⁻¹) := by
  have shift_inv : shift t⁻¹ a = (shift t a)⁻¹ := by simp [shift, mul_assoc]
  have perm : f (shift t a) * f (shift t⁻¹ a) = f t * f t⁻¹ := by
    rw [shift_inv]
    rcases (show shift t a = t ∨ shift t a = t⁻¹ from stable a) with h | h
    · rw [h]
    · rw [h,inv_inv,mul_comm]
  have eq := congrArg₂ (· * ·) (h t) (h t⁻¹)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (ρ a _), mul_mul_mul_comm (ρ t x),
    ← map_mul,perm,sum,show x ^ 3 = x * (x*x) from by rw [pow_succ,pow_two,mul_assoc]] at eq
  apply mul_right_cancel (b := x*x)
  rw [eq]
  ac_rfl

theorem gauge₂ {j : G → G → A} (h : IsTwistedTwoCocycle ρ j) :
    ∃ s : G → A, ∀ a b, j a b * s (a*b) = ρ a (s b) * s a :=
  ⟨fun a => insert₂ j a t * insert₂ j a t⁻¹, fun a b =>
    pair_sum t stable sum a (j a b) (insert₂ j b) (insert₂ j a) (insert₂ j (a*b))
      (insertion₂ h a b)⟩

theorem gauge₃ {w : G → G → G → A} (h : IsTwistedThreeCocycle ρ w) :
    ∃ j : G → G → A, ∀ a b c, w a b c * j (a*b) c * j a b =
      ρ a (j b c) * j a (b*c) := by
  refine ⟨fun a b => insert₃ w a b t * insert₃ w a b t⁻¹,fun a b c => ?_⟩
  have eq := pair_sum t stable sum a (w a b c) (insert₃ w b c) (insert₃ w a (b*c))
    (fun z => insert₃ w (a*b) c z * insert₃ w a b z) (insertion₃ h a b c)
  rw [eq.symm, mul_assoc, mul_mul_mul_comm (insert₃ w _ _ t)]

end TwistedAveraging
end CatLib
