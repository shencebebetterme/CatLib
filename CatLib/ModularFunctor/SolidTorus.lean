/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:41:13 +08:00
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.FunProp

/-! # Extensions over the solid torus -/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.SolidTorus

open scoped ComplexConjugate
local notation "D" => Metric.closedBall (0 : ℂ) 1

/-- The boundary inclusion, in meridian–longitude order. -/
def boundary (u v : Circle) : D × Circle :=
  (⟨u, by simp⟩, v)

/-- Multiply the disk coordinate by a circle-valued function of the longitude. -/
def twist (n : ℤ) (p : D × Circle) : D × Circle :=
  (⟨(↑(p.2 ^ n) : ℂ) * (p.1 : ℂ), by
    have h := p.1.property
    simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact h⟩, p.2)

/-- Opposite meridian twists cancel on the whole disk. -/
theorem cancel (n : ℤ) (p : D × Circle) : twist (-n) (twist n p) = p := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (↑(p.2 ^ (-n)) : ℂ) * ((↑(p.2 ^ n) : ℂ) * (p.1 : ℂ)) = _
  rw [← mul_assoc, ← Circle.coe_mul, zpow_neg, inv_mul_cancel, Circle.coe_one, one_mul]

/-- Rotate each meridian disk by `n` times the longitude angle. -/
def shear (n : ℤ) : (D × Circle) ≃ₜ (D × Circle) where
  toFun := twist n
  invFun := twist (-n)
  left_inv := cancel n
  right_inv p := by simpa using cancel (-n) p
  continuous_toFun := by unfold twist; fun_prop (disch := simp)
  continuous_invFun := by unfold twist; fun_prop (disch := simp)

/-- The shear restricts to the torus action with matrix `[[1,n],[0,1]]`. -/
theorem shear_boundary (n : ℤ) (u v : Circle) :
    shear n (boundary u v) = boundary (u * v^n) v := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (↑(v^n) : ℂ) * u = ↑(u * v^n)
  rw [Circle.coe_mul, mul_comm]

/-- Reflection on both factors. -/
def flip (p : D × Circle) : D × Circle :=
  (⟨conj (p.1 : ℂ), by simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using p.1.property⟩, p.2⁻¹)

/-- Simultaneous reflection is an involution. -/
theorem twice (p : D × Circle) : flip (flip p) = p := by
  ext <;> simp [flip]

/-- Reflection in the disk and reversal of the core together extend minus
the identity on the first homology of the boundary. -/
def reversal : (D × Circle) ≃ₜ (D × Circle) where
  toFun := flip
  invFun := flip
  left_inv := twice
  right_inv := twice
  continuous_toFun := by unfold flip; fun_prop
  continuous_invFun := by unfold flip; fun_prop

/-- Both circle coordinates are inverted on the boundary. -/
theorem reversal_boundary (u v : Circle) :
    reversal (boundary u v) = boundary u⁻¹ v⁻¹ := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  exact u.coe_inv_eq_conj.symm

end CatLib.ModularFunctor.SolidTorus
end
