/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:56:37 +08:00
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-! # Ultrametric determinant comparison

In the determinant comparison of §7 of Hexagon 2612.01644v2, an orthonormal
basis identifies a multiplicative norm with the maximum absolute value of
its coordinates. The comparison is first proved for the determinant of a
fixed family of vectors. Taking negative logarithms for a basis gives the
additive comparison and the weighted estimate.
-/

public section
namespace CatLib.Frobenius
open Module
open scoped NNReal

variable {k : Type*} [Field k] (v : AbsoluteValue k ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the nonarchimedean determinant bound there is no factorial loss. -/
theorem abv_det_le_prod (hv : IsNonarchimedean v) (M : Matrix ι ι k)
    (B : ι → ℝ) (h : ∀ i j, v (M i j) ≤ B j) :
    v M.det ≤ ∏ j, B j := by
  rw [Matrix.det_apply]
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun σ _ => ?_)
  have hp : v (∏ i, M (σ i) i) ≤ ∏ i, B i := by
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simpa [hs, Units.smul_def] using hp

variable {E : Type*} [AddCommGroup E] [Module k E]

/-- The multiplicative norm in which the given basis is orthonormal.
The empty basis gives the zero norm on the zero space. -/
noncomputable def coordSupNorm (e : Basis ι k E) (x : E) : ℝ≥0 :=
  Finset.univ.sup fun i => ⟨v (e.repr x i), v.nonneg _⟩

omit [DecidableEq ι] in
theorem coeff_le_coordSupNorm (e : Basis ι k E) (x : E) (i : ι) :
    v (e.repr x i) ≤ coordSupNorm v e x :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j =>
    (⟨v (e.repr x j), v.nonneg _⟩ : ℝ≥0)) (Finset.mem_univ i))

@[simp] theorem coordSupNorm_basis (e : Basis ι k E) (j : ι) :
    coordSupNorm v e (e j) = 1 := by
  refine le_antisymm (Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_)
    (NNReal.coe_le_coe.mp ?_)
  · change v (e.repr (e j) i) ≤ 1
    rw [Basis.repr_self_apply]
    split <;> simp
  · simpa using coeff_le_coordSupNorm v e (e j) j

/-- Multiplicative form of the determinant comparison in §7. If the norm in
the basis `e` is at most `C` times the norm in `f`, the volume of any fixed
frame increases by a factor of at most `C ^ dim E`. -/
theorem abv_det_le_of_coordSupNorm_le (hv : IsNonarchimedean v)
    (e f : Basis ι k E) (C : ℝ) (h : ∀ x, (coordSupNorm v e x : ℝ) ≤ C * coordSupNorm v f x)
    (b : ι → E) :
    v (e.toMatrix b).det ≤ C ^ Fintype.card ι * v (f.toMatrix b).det := by
  have hc : v (e.toMatrix f).det ≤ C ^ Fintype.card ι := by
    have he : ∀ i j, v (e.toMatrix f i j) ≤ C := by
      intro i j
      refine (coeff_le_coordSupNorm v e (f j) i).trans ?_
      simpa using h (f j)
    simpa using abv_det_le_prod v hv (e.toMatrix f) (fun _ => C) he
  rw [← e.toMatrix_mul_toMatrix f b, Matrix.det_mul, map_mul]
  exact mul_le_mul_of_nonneg_right hc (v.nonneg _)

/-- The determinant norm of a fixed frame is independent of the choice
of orthonormal basis. -/
theorem abv_det_eq_of_coordSupNorm_eq (hv : IsNonarchimedean v)
    (e f : Basis ι k E) (h : ∀ x, coordSupNorm v e x = coordSupNorm v f x)
    (b : ι → E) :
    v (e.toMatrix b).det = v (f.toMatrix b).det := by
  apply le_antisymm
  · simpa using abv_det_le_of_coordSupNorm_le v hv e f 1 (fun x => by simp [h]) b
  · simpa using abv_det_le_of_coordSupNorm_le v hv f e 1 (fun x => by simp [h]) b

theorem abv_det_transition_eq_one (hv : IsNonarchimedean v)
    (e f : Basis ι k E) (h : ∀ x, coordSupNorm v e x = coordSupNorm v f x) :
    v (e.toMatrix f).det = 1 := by
  rw [abv_det_eq_of_coordSupNorm_eq v hv e f h, Basis.toMatrix_self, Matrix.det_one, map_one]

/-- Value of the determinant vector given by the fixed basis `b` in the
additive convention of §7, with `e` orthonormal. -/
noncomputable def detValue (e b : Basis ι k E) : ℝ :=
  -Real.log (v (e.toMatrix b).det)

/-- A pointwise increase of at most `a` in additive values raises the
determinant value by at most `a` times the dimension. -/
theorem detValue_le_of_coordSupNorm_le (hv : IsNonarchimedean v)
    (e f b : Basis ι k E) (a : ℝ)
    (h : ∀ x, (coordSupNorm v e x : ℝ) ≤ Real.exp a * coordSupNorm v f x) :
    detValue v f b ≤ detValue v e b + a * Fintype.card ι := by
  have hp (g : Basis ι k E) : 0 < v (g.toMatrix b).det := by
    apply v.pos_iff.mpr
    have he : (g.toMatrix b).det * (b.toMatrix g).det = 1 := by
      rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one he
  have ht := Real.log_le_log (hp e) (abv_det_le_of_coordSupNorm_le v hv e f _ h b)
  rw [Real.log_mul (pow_ne_zero _ (Real.exp_pos a).ne') (hp f).ne',
    Real.log_pow, Real.log_exp, mul_comm (Fintype.card ι : ℝ)] at ht
  unfold detValue
  linarith

/-- Weighted determinant comparison for a family of multiplicity spaces.
The total weighted dimension is computed directly from the given bases. -/
theorem weighted_detValue_le (hv : IsNonarchimedean v) {J : Type*} [Fintype J]
    {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (e f b : ∀ j, Basis (I j) k (V j)) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : ℝ)
    (h : ∀ j x, (coordSupNorm v (e j) x : ℝ) ≤ Real.exp a * coordSupNorm v (f j) x) :
    (∑ j, w j * detValue v (f j) (b j)) ≤
      (∑ j, w j * detValue v (e j) (b j)) + a * ∑ j, w j * Fintype.card (I j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm a, ← mul_add]
  exact mul_le_mul_of_nonneg_left (detValue_le_of_coordSupNorm_le v hv _ _ _ _ (h j)) (hw j)

end CatLib.Frobenius
