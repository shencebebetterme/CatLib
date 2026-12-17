/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:16:23 +08:00
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Injectivity of Cauchy matrices on finite subsets

The kernel of `(1 - xᵢ yⱼ)⁻¹` is trivial for distinct row parameters
and distinct column parameters, provided all denominators are nonzero.
-/

@[expose] public section
namespace CatLib
open scoped Classical

variable {ι : Type*} {K : Type*} [Field K]

/-- Eliminate one pole of a rational function with distinct simple poles.
The remaining equations again form a Cauchy system. -/
theorem cauchy_unique (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (s : Finset ι) (d : ∀ i ∈ s, ∀ j ∈ s, 1 - x i * y j ≠ 0)
    (p : ι → K) (h : ∀ i ∈ s, (∑ j ∈ s, (1 - x i * y j)⁻¹ * p j) = 0) :
    ∀ i ∈ s, p i = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ne ih =>
    have ha := Finset.mem_insert_self a s
    have sub := Finset.subset_insert a s
    let v := fun j => (y j - y a) * p j / (1 - x a * y j)
    have eq (i : ι) (hi : i ∈ s) : (∑ j ∈ s, (1 - x i * y j)⁻¹ * v j) = 0 := by
      have ni := sub_ne_zero.mpr (hx.ne (show i ≠ a by rintro rfl; contradiction))
      apply mul_left_cancel₀ ni
      have e : (x i - x a) * (∑ j ∈ insert a s, (1 - x i * y j)⁻¹ * v j) =
          (1 - x i * y a) * (∑ j ∈ insert a s, (1 - x i * y j)⁻¹ * p j) -
          (1 - x a * y a) * (∑ j ∈ insert a s, (1 - x a * y j)⁻¹ * p j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have di := d i (sub hi) j hj
        have da := d a ha j hj
        unfold v
        field_simp
        ring
      rw [h i (sub hi), h a ha, Finset.sum_insert ne, show v a = 0 by simp [v],
        mul_zero,zero_add,mul_zero,mul_zero,sub_zero] at e
      rw [mul_zero]
      exact e
    have result := ih (fun i hi j hj => d i (sub hi) j (sub hj)) v eq
    have zero (i : ι) (hi : i ∈ s) : p i = 0 := by
      have nv := sub_ne_zero.mpr (hy.ne (show i ≠ a by rintro rfl; contradiction))
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (result i hi)).resolve_right
        (d a ha i (sub hi)))).resolve_left nv
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · have e := h i ha
      rw [Finset.sum_insert ne, Finset.sum_eq_zero (fun j hj => by rw [zero j hj,mul_zero]),
        add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero (d i ha i ha))
    · exact zero i hi

end CatLib
