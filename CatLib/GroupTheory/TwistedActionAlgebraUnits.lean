/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:50:23 +08:00
-/
module

public import CatLib.GroupTheory.TwistedActionAlgebra

/-! # Weighted translations in a twisted action groupoid

For a fixed label x, the weighted sum U(f,x) = ∑_s f(s)[s,x] multiplies
by twisted translation of functions. In particular U(1,x) is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedActionAlgebra
open scoped BigOperators Classical
variable {X G k : Type*} [Group G] [Field k] [Fintype X] [Fintype G]
  {ρ : G →* Equiv.Perm X} {θ : X → G → G → kˣ} (h : IsActionGroupoidCocycle ρ θ)

/-- The weighted translation U(f,x) has weight f(s) on every arrow ending at s. -/
def weighted (f : X → k) (x : G) : algebra ρ θ h := ∑ s : X, f s • basis ρ θ h (s,x)

/-- Translation of the second weight and the multiplier θ determine U(f,x)U(j,y). -/
theorem weighted_mul (f j : X → k) (x y : G) : weighted h f x * weighted h j y =
    weighted h (fun s => f s * j (ρ x⁻¹ s) * (θ s x y : k)) (x*y) := by
  unfold weighted
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp [Finset.mul_sum, basis_mul, smul_ite, smul_smul, mul_comm, mul_left_comm]

/-- The unit is the translation with constant weight 1 and identity label. -/
theorem weighted_one : weighted h (fun _ => 1) 1 = 1 := by
  simpa [weighted] using sum_basis_one ρ θ h

include h in
omit [Fintype X] [Fintype G] in
/-- Reversing an arrow interchanges θ(s,x,x⁻¹) and θ(x⁻¹s,x⁻¹,x). -/
theorem theta_inverse (s : X) (x : G) : θ (ρ x⁻¹ s) x⁻¹ x = θ s x x⁻¹ := by
  simpa only [mul_inv_cancel, inv_mul_cancel, h.left_unit, h.right_unit, mul_one] using
    (h.assoc s x x⁻¹ x).symm

/-- The sum U_x of all arrows labeled x is a unit. The coefficient on [s,x⁻¹]
in the inverse is θ(s,x⁻¹,x)⁻¹. -/
def translation (x : G) : (algebra ρ θ h)ˣ where
  val := weighted h (fun _ => 1) x
  inv := weighted h (fun s => (↑((θ s x⁻¹ x)⁻¹) : k)) x⁻¹
  val_inv := by
    rw [weighted_mul, mul_inv_cancel, ← weighted_one h]
    congr 1
    funext s
    rw [theta_inverse h s x, one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  inv_val := by
    rw [weighted_mul, inv_mul_cancel, ← weighted_one h]
    congr 1
    funext s
    rw [mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end CatLib.TwistedActionAlgebra
