/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:29:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConfigurationPencil
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Sending every collision to 1 with no other finite branch values than 0 and 1. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Filter Function Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {n : ℕ}


open Polynomial

variable {K : Type} [Field K] [CharZero K]

abbrev extPoly (K : Type) [Field K] [CharZero K] (h : ℚ[X]) := h.map (algebraMap ℚ K)

theorem rat_map (j : K →+* ℂ) (h : ℚ[X]) :
    (extPoly K h).map j = extPoly ℂ h := by
  rw [extPoly,extPoly,Polynomial.map_map,Subsingleton.elim (j.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]

theorem rat_eval (j : K →+* ℂ) (h : ℚ[X]) (z : K) :
    (extPoly ℂ h).eval (j z) = j ((extPoly K h).eval z) := by
  rw [← rat_map j,eval_map,eval₂_at_apply]

structure Cover (n : ℕ) where
  poly : ℚ[X]
  pos : 0 < poly.natDegree
  marks : ∀ u : Pair n, poly.eval (value u) = 1
  branch : ∀ z, (derivative (extPoly ℂ poly)).eval z = 0 →
    (extPoly ℂ poly).eval z = 0 ∨ (extPoly ℂ poly).eval z = 1

def square : ℚ[X] := (C 2 * X - C 1)^2

theorem sq_mark (z : K) (e : z = 0 ∨ z = 1) : aeval z square = 1 := by
  rcases e with rfl|rfl <;> norm_num [square]

theorem sq_crit (z : K) (e : aeval z (derivative square) = 0) : aeval z square = 0 := by
  simp only [square,derivative_pow,derivative_C,derivative_mul,derivative_X,
    map_mul,map_sub,map_pow,aeval_C,aeval_X,map_one,map_natCast] at e
  norm_num at e
  simp [square]
  grind

variable [IsAlgClosed K]

/-- A further quadratic composition leaves the fibre over zero free
of the original punctures, even if some previously mapped to zero. -/
def postcompose (j : K →+* ℂ) (g : ℚ[X]) (d : 0 < g.natDegree)
    (m : ∀ u : Pair n, g.eval (value u) = 0 ∨ g.eval (value u) = 1)
    (c : ∀ z : K, aeval z (derivative g) = 0 → aeval z g = 0 ∨ aeval z g = 1) :
    Cover n where
  poly := square.comp g
  pos := by
    rw [natDegree_comp,square,natDegree_pow,natDegree_sub_C,
      natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0),natDegree_X]
    omega
  marks := by
    intro u
    rw [eval_comp]
    simpa only [coe_aeval_eq_eval] using sq_mark _ (m u)
  branch := by
    intro z hz
    rw [extPoly,derivative_map,eval_map_algebraMap,derivative_comp,map_mul,
      mul_eq_zero,aeval_comp] at hz
    rw [extPoly,eval_map_algebraMap,aeval_comp]
    rcases hz with e|e
    · have ne : extPoly K (derivative g) ≠ 0 := map_ne_zero (derivative_ne_zero.mpr d.ne')
      have root : ((extPoly K (derivative g)).map j).IsRoot z := by
        rw [rat_map,IsRoot.def,extPoly,eval_map_algebraMap]
        exact e
      obtain ⟨x,rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot ne root
      rw [← eval_map_algebraMap,rat_eval,map_eq_zero_iff _ j.injective,extPoly,
        eval_map_algebraMap] at e
      refine Or.inr (sq_mark _ ?_)
      rw [← eval_map_algebraMap,rat_eval,extPoly,eval_map_algebraMap]
      rcases c x e with h|h <;> simp [h]
    exact Or.inl (sq_crit _ e)

end CatLib.Frobenius.Pencil
