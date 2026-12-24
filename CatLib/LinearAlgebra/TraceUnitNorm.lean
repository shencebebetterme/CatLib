/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:46:38 +08:00
-/
module

public import CatLib.LinearAlgebra.ProductSupport
public import CatLib.LinearAlgebra.HausdorffEquality

/-! # Trace-norm one and partial isometries

With trace norm one, equality in the trace and operator norm
comparison determines the full scale of norms from the square
of the Hilbert–Schmidt norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open scoped Classical
attribute [local irreducible] schatten
set_option maxHeartbeats 450000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
    {x : A}
local notation "p" => ht.schatten

theorem partial_norms (n : x ≠ 0) (h : x*star x*x = x) :
    p 0 x = 1 ∧ p 1 x = p (1/2) x ^ 2 := by
  rw [ht.schatten_partial h n (by simp),ht.schatten_partial h n (by simp),ht.schatten_two,
    Real.rpow_zero,Real.rpow_one]
  exact ⟨rfl,rfl⟩

theorem unit_partial (v : p 1 x = 1) (h : p 0 x = p (1/2) x ^ 2) :
    MultipleOfPartial x :=
  (ht.schatten_partial_iff x).mp (by rw [h,v,mul_one])

theorem unit_norms (v : p 1 x = 1) (h : p 0 x = p (1/2) x ^ 2)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : p a x = (p (1/2) x ^ 2) ^ (1-a) := by
  have w := ht.unit_partial v h
  have n : x ≠ 0 := fun k => zero_ne_one (by rw [k,ht.schatten_zero (by simp)] at v; exact v)
  have q := ht.schatten_pos 0 n
  have u := (ht.support_partial_iff x).mpr w
  rw [v] at u
  have e : ht.size x = (p 0 x)⁻¹ := eq_inv_of_mul_eq_one_right u.symm
  rw [ht.schatten_multiple w ha,← h,e,Real.inv_rpow q.le,Real.rpow_sub q,
    Real.rpow_one,div_eq_mul_inv]

theorem squeeze_norms {v : ℝ} (u : 0 < v) (b : p 1 x ≤ 1)
    (o : p 0 x ≤ v) (e : p (1/2) x ^ 2 = v) :
    p 1 x = 1 ∧ p 0 x = v := by
  have k : v ≤ p 0 x * p 1 x := e.symm.le.trans (ht.schatten_two_le x)
  have g := le_antisymm o (k.trans (mul_le_of_le_one_right (ht.schatten_nonneg _ _) b))
  rw [g] at k
  exact ⟨le_antisymm b (le_of_mul_le_mul_left ((mul_one v).le.trans k) u),g⟩

end CatLib.IsPositiveTrace
