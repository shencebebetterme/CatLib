/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:01:41 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import CatLib.NumberTheory.OrderUnit
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Residues in a character order

Suppose an integral character `d` is paired with a rational character
`χ` of codegree `f`. If the sum of the remaining terms in the unit
column depends only on `d x`, the residue of `χ x` modulo `f` is
determined by `d x`. We use this for both the ordinary and signed
Grothendieck rings. No maximal-order assumption is required.
-/

@[expose] public section
namespace CatLib

theorem integer_of_fixed_real {x : ℝ} (int : IsIntegral ℤ (x : ℂ))
    (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (x : ℂ) = (x : ℂ)) : ∃ z : ℤ, x = z := by
  obtain ⟨z,h⟩ := integer_of_fixed_complex int fixed
  exact ⟨z,by exact_mod_cast h.symm⟩

theorem nat_of_fixed_real {x : ℝ} (pos : 0 < x) (int : IsIntegral ℤ (x : ℂ))
    (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (x : ℂ) = (x : ℂ)) : ∃ n : ℕ, 0 < n ∧ x = n := by
  obtain ⟨z,h⟩ := integer_of_fixed_real int fixed
  have hp : 0 < (z:ℝ) := pos.trans_eq h
  have zp : 0 < z := by exact_mod_cast hp
  refine ⟨z.toNat,by omega,?_⟩
  rw [h,← Int.cast_natCast,Int.toNat_of_nonneg zp.le]

/-- The two evaluations and the trace formula for their unit column. -/
structure CharacterOrder (R : Type*) [Ring R] where
  value : R →+* ℂ
  rational : R →+* ℂ
  modulus : ℕ
  positive : 0 < modulus
  algebraic (x : R) : IsIntegral ℤ (value x)
  integer (x : R) : ∃ k : ℤ, (k : ℂ) = rational x
  weight : ℂ → ℂ
  unit_column (x : R) : ∃ k : ℤ, weight (value x) + rational x / modulus = k

namespace CharacterOrder
variable {R : Type*} [Ring R] (o : CharacterOrder R)

/-- A representative in the integral ring with the indicated residue. -/
def Represents (a : ℤ) (z : ℂ) : Prop :=
  ∃ x : R, o.value x = z ∧ ∃ k : ℤ, o.rational x = a + (o.modulus : ℂ)*k

namespace Represents
variable {o} {a b : ℤ} {z w : ℂ}

theorem exact_pair {x : R} (v : o.value x = z) (r : o.rational x = a) :
    o.Represents a z :=
  ⟨x,v,0,by simpa using r⟩

theorem of_int (o : CharacterOrder R) (a : ℤ) : o.Represents a (a : ℂ) :=
  ⟨a, map_intCast _ _, 0, by simp⟩

theorem add (hz : o.Represents a z) (hw : o.Represents b w) :
    o.Represents (a+b) (z+w) := by
  obtain ⟨x, rfl, k, e⟩ := hz
  obtain ⟨y, rfl, l, e'⟩ := hw
  refine ⟨x+y, map_add _ _ _, k+l, ?_⟩
  rw [map_add, e, e', Int.cast_add, Int.cast_add]
  ring

theorem mul (hz : o.Represents a z) (hw : o.Represents b w) :
    o.Represents (a*b) (z*w) := by
  obtain ⟨x, rfl, k, e⟩ := hz
  obtain ⟨y, rfl, l, e'⟩ := hw
  refine ⟨x*y, map_mul _ _ _, a*l+b*k+o.modulus*k*l, ?_⟩
  rw [map_mul, e, e']
  push_cast
  ring

theorem integral (hz : o.Represents a z) : IsIntegral ℤ z := by
  obtain ⟨x, rfl, -⟩ := hz
  exact o.algebraic x

theorem trace (hz : o.Represents a z) :
    ∃ k : ℤ, o.weight z + a / (o.modulus : ℂ) = k := by
  obtain ⟨x, rfl, l, e⟩ := hz
  obtain ⟨k, h⟩ := o.unit_column x
  have nz : (o.modulus : ℂ) ≠ 0 := by exact_mod_cast o.positive.ne'
  rw [e, add_div, mul_div_cancel_left₀ _ nz, ← add_assoc] at h
  exact ⟨k-l, by rw [Int.cast_sub]; exact eq_sub_of_add_eq h⟩

theorem of_trace (mem : z ∈ o.value.range)
    (tr : ∃ k : ℤ, o.weight z + a / (o.modulus : ℂ) = k) :
    o.Represents a z := by
  obtain ⟨x, rfl⟩ := RingHom.mem_range.mp mem
  obtain ⟨l, h⟩ := tr
  obtain ⟨k, e⟩ := o.unit_column x
  refine ⟨x, rfl, k-l, ?_⟩
  have nz : (o.modulus : ℂ) ≠ 0 := by exact_mod_cast o.positive.ne'
  have diff : (o.rational x - a)/o.modulus = k-l := by rw [sub_div, ← h, ← e]; ring
  rw [Int.cast_sub, mul_comm]
  exact sub_eq_iff_eq_add'.mp ((div_eq_iff nz).mp diff)

theorem residue (hz : o.Represents a z) (hw : o.Represents b z) :
    a ≡ b [ZMOD (o.modulus : ℤ)] := by
  obtain ⟨k, h⟩ := hz.trace
  obtain ⟨l, e⟩ := hw.trace
  have nz : (o.modulus : ℂ) ≠ 0 := by exact_mod_cast o.positive.ne'
  apply Int.modEq_iff_dvd.mpr
  refine ⟨l-k, ?_⟩
  have diff : ((b : ℂ)-a)/o.modulus = l-k := by rw [sub_div, ← h, ← e]; ring
  have result := (div_eq_iff nz).mp diff
  rw [mul_comm] at result
  exact_mod_cast result

theorem nat_residue {n m : ℕ} (hz : o.Represents n (m : ℂ)) :
    m % o.modulus = n % o.modulus := by
  apply Int.natCast_modEq_iff.mp
  exact (show o.Represents m (m : ℂ) by simpa using of_int o (m : ℤ)).residue hz

/-- The unit residue is preserved by inversion in the integral order. -/
theorem inv (hz : o.Represents 1 z) (ne : z ≠ 0) (h : IsIntegral ℤ z⁻¹) :
    o.Represents 1 z⁻¹ := by
  have mem : z ∈ o.value.range := by
    obtain ⟨x, e, -⟩ := hz
    exact ⟨x, e⟩
  obtain ⟨y, hy⟩ := RingHom.mem_range.mp (inv_mem_of_integral_inv o.value.range mem h)
  obtain ⟨b, eb⟩ := o.integer y
  have hb : o.Represents b z⁻¹ := ⟨y, hy, 0, by simp [eb]⟩
  have p : o.Represents b 1 := by simpa [ne] using hb.mul hz
  have one : o.Represents 1 1 := by simpa using of_int o 1
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (one.residue p)
  refine ⟨y, hy, k, ?_⟩
  rw [← eb]
  exact_mod_cast (sub_eq_iff_eq_add'.mp hk)

theorem natural {x : ℝ} {a : ℕ} (h : o.Represents a (x : ℂ))
    (pos : 0 < x) (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (x : ℂ) = (x : ℂ)) :
    ∃ n : ℕ, 0 < n ∧ x = n ∧ n ≡ a [MOD o.modulus] := by
  obtain ⟨n,hn,eq⟩ := nat_of_fixed_real pos h.integral fixed
  rw [eq,Complex.ofReal_natCast] at h
  exact ⟨n,hn,eq,h.nat_residue⟩

theorem add_real {x y : ℝ} {m n : ℕ} (h : o.Represents m (x : ℂ))
    (l : o.Represents n (y : ℂ)) : o.Represents (m+n : ℕ) ((x+y : ℝ) : ℂ) := by
  rw [Nat.cast_add,Complex.ofReal_add]
  exact h.add l

theorem mul_real {x y : ℝ} {m n : ℕ} (h : o.Represents m (x : ℂ))
    (l : o.Represents n (y : ℂ)) : o.Represents (m*n : ℕ) ((x*y : ℝ) : ℂ) := by
  rw [Nat.cast_mul,Complex.ofReal_mul]
  exact h.mul l

end Represents
end CharacterOrder
end CatLib
