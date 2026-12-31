/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:46:02 +08:00
-/
module

public import CatLib.FusionRing.TraceSpecialization
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Specializations with algebraic values on any finite set of coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000


abbrev Stage := Finset ℂ
abbrev Ground := ↥(algebraicClosure ℚ ℂ)
abbrev ring (s : Stage) := Algebra.adjoin Ground (s : Set ℂ)

/-- Evaluation at any algebraic point of the finitely generated coefficient
algebra. All subsequent statements are independent of this choice. -/
def point (s : Stage) : ring s →ₐ[Ground] Ground := by
  letI : IsAlgClosed Ground := IsAlgClosure.isAlgClosed ℚ
  have : Algebra.FiniteType Ground (ring s) := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  exact (Affine.exists_point_of_nonempty_open Ground (Set.univ : Set (PrimeSpectrum (ring s)))
    isOpen_univ Set.univ_nonempty).choose

def atPoint (s : Stage) (x : ℂ) : ℂ :=
  if h : x ∈ ring s then (point s ⟨x,h⟩ : Ground) else 0

theorem algebraic (s : Stage) (x : ℂ) : IsAlgebraic ℚ (atPoint s x) := by
  apply mem_algebraicClosure_iff.mp
  unfold atPoint
  split
  · exact Subtype.property _
  exact zero_mem _

theorem eval_mem {s : Stage} {x : ℂ} (h : x ∈ ring s) :
    atPoint s x = (point s ⟨x,h⟩ : Ground) := dite_eq_left h

@[simp] theorem eval_zero (s : Stage) : atPoint s 0 = 0 := by
  rw [eval_mem (zero_mem _)]
  exact congrArg ((↑) : Ground → ℂ) (map_zero (point s))

@[simp] theorem eval_one (s : Stage) : atPoint s 1 = 1 := by
  rw [eval_mem (one_mem _)]
  exact congrArg ((↑) : Ground → ℂ) (map_one (point s))

theorem eval_mul {s : Stage} {x y : ℂ} (hx : x ∈ ring s) (hy : y ∈ ring s) :
    atPoint s (x*y) = atPoint s x * atPoint s y := by
  rw [eval_mem (mul_mem hx hy),eval_mem hx,eval_mem hy]
  exact congrArg ((↑) : Ground → ℂ) (map_mul (point s) ⟨x,hx⟩ ⟨y,hy⟩)

theorem eval_add {s : Stage} {x y : ℂ} (hx : x ∈ ring s) (hy : y ∈ ring s) :
    atPoint s (x+y) = atPoint s x + atPoint s y := by
  rw [eval_mem (add_mem hx hy),eval_mem hx,eval_mem hy]
  exact congrArg ((↑) : Ground → ℂ) (map_add (point s) ⟨x,hx⟩ ⟨y,hy⟩)

theorem eval_sub {s : Stage} {x y : ℂ} (hx : x ∈ ring s) (hy : y ∈ ring s) :
    atPoint s (x-y) = atPoint s x - atPoint s y := by
  rw [eval_mem (sub_mem hx hy),eval_mem hx,eval_mem hy]
  exact congrArg ((↑) : Ground → ℂ) (map_sub (point s) ⟨x,hx⟩ ⟨y,hy⟩)

theorem eventually_mem (x : ℂ) : ∀ᶠ s : Stage in atTop, x ∈ ring s := by
  filter_upwards [eventually_ge_atTop ({x} : Stage)] with s h
  exact Algebra.subset_adjoin (h (Finset.mem_singleton_self x))

theorem eventually_ne {x : ℂ} (h : x ≠ 0) : ∀ᶠ s : Stage in atTop, atPoint s x ≠ 0 := by
  filter_upwards [eventually_mem x,eventually_mem x⁻¹] with s u v
  have e := eval_mul u v
  rw [mul_inv_cancel₀ h,eval_one] at e
  exact left_ne_zero_of_mul (e ▸ one_ne_zero)


theorem eval_sum {I : Type} {s : Stage} {v : I → ℂ} {b : Finset I}
    (h : ∀ i ∈ b, v i ∈ ring s) : atPoint s (∑ i ∈ b, v i) = ∑ i ∈ b, atPoint s (v i) := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert a b ab ih =>
    rw [Finset.sum_insert ab,Finset.sum_insert ab,eval_add (h _ (Finset.mem_insert_self _ _))
      (Subalgebra.sum_mem _ (fun i hi => h i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

end CatLib.Frobenius.AlgebraicPoints
