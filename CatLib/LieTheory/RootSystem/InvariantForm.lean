/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:39:43 +08:00
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-! # Invariant forms on an irreducible real root system -/

@[expose] public section
namespace CatLib.LieTheory
open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} (B C : P.InvariantForm)

/-- A reflection-invariant form satisfies `2 B(α,y) = α∨(y) B(α,α)`. -/
theorem two_mul_form_root (i : ι) (y : M) :
    2 * B.form (P.root i) y = P.coroot' i y * B.form (P.root i) (P.root i) := by
  have h := B.isOrthogonal_reflection i (P.root i) y
  rw [P.reflection_apply_self, P.reflection_apply, map_neg, LinearMap.neg_apply,
    map_sub, map_smul, smul_eq_mul] at h
  linear_combination -h

/-- Invariance under root reflections implies invariance under the Weyl group. -/
theorem form_weyl (w : P.weylGroup) (x y : M) :
    B.form (w • x) (w • y) = B.form x y := by
  obtain ⟨g,hg⟩ := w
  change B.form (g • x) (g • y) = _
  induction hg using weylGroup.induction generalizing x y with
  | mem i => rw [Equiv.reflection_smul, Equiv.reflection_smul, B.apply_reflection_reflection]
  | one => simp
  | mul a b _ _ ih jh => rw [mul_smul, mul_smul, ih, jh]

variable [P.IsIrreducible]

/-- On an irreducible root system two invariant forms are proportional.
The squared lengths of any one root fix their ratio. -/
theorem invariantForm_proportional (i : ι) (x y : M) :
    B.form x y * C.form (P.root i) (P.root i) =
      C.form x y * B.form (P.root i) (P.root i) := by
  have hx : x ∈ Submodule.span ℝ (MulAction.orbit P.weylGroup (P.root i)) := by
    rw [P.span_orbit_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,rfl⟩ := MulAction.mem_orbit_iff.mp hz
    have eq (D : P.InvariantForm) :
        2 * D.form (w • P.root i) y = P.coroot' i (w⁻¹ • y) * D.form (P.root i) (P.root i) := by
      simpa only [smul_inv_smul] using
        (congrArg (fun a : ℝ => 2 * a) (form_weyl D w (P.root i) (w⁻¹ • y))).trans
          (two_mul_form_root D i (w⁻¹ • y))
    linear_combination (C.form (P.root i) (P.root i) / 2) * eq B -
      (B.form (P.root i) (P.root i) / 2) * eq C
  | zero => simp
  | add x z _ _ h g => simp only [map_add, LinearMap.add_apply, add_mul, h, g]
  | smul r x _ h => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, h]

/-- Positivity on a single root gives a positive definite invariant form. -/
theorem invariantForm_pos [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic]
    (i : ι) (hi : 0 < B.form (P.root i) (P.root i)) (x : M) (hx : x ≠ 0) :
    0 < B.form x x := by
  have pos (y : M) (hy : y ≠ 0) : 0 < P.toInvariantForm.form y y :=
    P.rootForm_pos_of_ne_zero (by simp) hy
  have p := mul_pos (pos x hx) hi
  rw [← invariantForm_proportional B P.toInvariantForm i x x] at p
  exact pos_of_mul_pos_left p (pos _ (P.ne_zero i)).le

end CatLib.LieTheory
