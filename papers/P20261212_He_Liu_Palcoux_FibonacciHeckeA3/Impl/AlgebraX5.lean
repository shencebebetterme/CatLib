/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5.Data
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination

/-! # Proposition 8.1, the associativity equations on 1 ⊕ X₅

The 25 by 4 matrix in `Data` comes from the exact transport of He, Liu and
Palcoux. We verify the substitution on all 25 rows and a left inverse on
the first three columns over `ℤ[φ,i]`. The resulting linear kernel theorem
over `ℂ` gives every solution of the quadratic system, including the
square-zero solution. Identifying these coordinates with the connection
and proving separability are separate from this calculation.
-/

@[expose] public section
namespace CatLib.MoritaClassification.AlgebraX5
open scoped goldenRatio
open Complex (I)

namespace Quad

def scalar (n : ℕ) : Quad := ⟨n,0,0,0⟩

def add (x y : Quad) : Quad := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩

def mul (x y : Quad) : Quad :=
  ⟨x.a*y.a + x.b*y.b - x.c*y.c - x.d*y.d,
   x.a*y.b + x.b*(y.a+y.b) - x.c*y.d - x.d*(y.c+y.d),
   x.a*y.c + x.b*y.d + x.c*y.a + x.d*y.b,
   x.a*y.d + x.b*(y.c+y.d) + x.c*y.b + x.d*(y.a+y.b)⟩

noncomputable def val (x : Quad) : ℂ :=
  ((x.a : ℂ) + x.b * φ) + ((x.c : ℂ) + x.d * φ) * I

@[simp] theorem val_scalar (n : ℕ) : (scalar n).val = (n : ℂ) := by
  simp [val, scalar]

@[simp] theorem val_add (x y : Quad) : (add x y).val = x.val + y.val := by
  simp only [val, add, Int.cast_add]
  ring

set_option maxHeartbeats 1000000 in
@[simp] theorem val_mul (x y : Quad) : (mul x y).val = x.val * y.val := by
  have hp : (φ : ℂ)^2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  simp only [val, mul, Int.cast_mul, Int.cast_add, Int.cast_sub]
  linear_combination
    -((x.c + x.d * (φ : ℂ)) * (y.c + y.d * (φ : ℂ))) * Complex.I_sq +
    ((x.d * (y.d : ℂ) - x.b * (y.b : ℂ)) - (x.b * (y.d : ℂ) + x.d * (y.b : ℂ)) * I) * hp

end Quad

def lnum : Quad :=
  ⟨-1017230700760651, -1673974894904853, -1199101828642268, -1935006977262554⟩
def unum : Quad := ⟨-15859892, -66430836, 179424609, 145181572⟩
def ld : ℕ := 9580820184100
def ud : ℕ := 15476450

/-- The cap coefficient printed on page 18. -/
noncomputable def lambda₀ : ℂ := lnum.val / ld

/-- The normalized trivalent coefficient printed on page 18. -/
noncomputable def u₀ : ℂ := unum.val / ud

theorem lambda₀_ne_zero : lambda₀ ≠ 0 := by
  apply div_ne_zero _ (by norm_num [ld])
  intro z
  have h := congrArg Complex.re z
  norm_num [Quad.val, lnum] at h
  linarith [Real.sqrt_nonneg 5]

/-- Substitution into the homogeneous equation after multiplying by `ld * ud²`. -/
private def residual (r : Row) : Quad :=
  open Quad in
  add (add (mul r.r (mul lnum (scalar (ud ^ 2))))
           (mul r.s (mul (mul unum unum) (scalar ld))))
      (add (mul r.t (mul unum (scalar (ud * ld))))
           (mul r.w (scalar (ld * ud ^ 2))))

private theorem all_rows : ∀ j, residual (rows j) = Quad.scalar 0 := by
  decide +kernel

/-- One entry of the product of the supplied left inverse and the first
three columns, before division by the common inverse scale. -/
private def Triple.entry (w : Triple) (c : Row → Quad) : Quad :=
  open Quad in
  add (add (mul w.x (c (rows pivot₀))) (mul w.y (c (rows pivot₁))))
    (mul w.z (c (rows pivot₂)))

private def coeff : Fin 3 → Row → Quad := ![Row.r, Row.s, Row.t]

private theorem pivot_product :
    ∀ i j, (inverse i).entry (coeff j) = Quad.scalar (if i = j then scale else 0) := by
  decide +kernel

noncomputable section

/-- The equation contributed by one row of cleared coefficients. -/
def Row.form (r : Row) (x y z w : ℂ) : ℂ :=
  r.r.val * x + r.s.val * y + r.t.val * z + r.w.val * w

theorem witness (j : Fin 25) : (rows j).form lambda₀ (u₀ ^ 2) u₀ 1 = 0 := by
  have h := congrArg Quad.val (all_rows j)
  simp only [residual, Quad.val_add, Quad.val_mul, Quad.val_scalar, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_zero] at h
  have lh : (ld : ℂ) ≠ 0 := by norm_num [ld]
  have uh : (ud : ℂ) ≠ 0 := by norm_num [ud]
  unfold Row.form lambda₀ u₀
  field_simp
  linear_combination h

private theorem extract {x y z : ℂ} (h : ∀ j, (rows j).form x y z 0 = 0) (i : Fin 3) :
    ((if i = 0 then scale else 0 : ℕ) : ℂ) * x +
    ((if i = 1 then scale else 0 : ℕ) : ℂ) * y +
    ((if i = 2 then scale else 0 : ℕ) : ℂ) * z = 0 := by
  rw [← Quad.val_scalar, ← Quad.val_scalar (if i = 1 then scale else 0),
    ← Quad.val_scalar (if i = 2 then scale else 0), ← pivot_product i 0, ← pivot_product i 1,
    ← pivot_product i 2]
  have h0 : coeff 0 = Row.r := rfl
  have h1 : coeff 1 = Row.s := rfl
  have h2 : coeff 2 = Row.t := rfl
  simp only [h0,h1,h2,Triple.entry,Quad.val_add,Quad.val_mul]
  have p := h pivot₀
  have q := h pivot₁
  have r := h pivot₂
  unfold Row.form at p q r
  linear_combination (inverse i).x.val * p + (inverse i).y.val * q + (inverse i).z.val * r

private theorem first_three {x y z : ℂ} (h : ∀ j, (rows j).form x y z 0 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have nz : (scale : ℂ) ≠ 0 := by norm_num [scale]
  exact ⟨by simpa [nz] using extract h 0, by simpa [nz] using extract h 1,
    by simpa [nz] using extract h 2⟩

/-- The linear nullspace is the span of `(λ₀,u₀²,u₀,1)`. -/
theorem kernel_iff (x y z w : ℂ) :
    (∀ j, (rows j).form x y z w = 0) ↔ x = w * lambda₀ ∧ y = w * u₀ ^ 2 ∧ z = w * u₀ := by
  constructor
  · intro h
    have hz : ∀ j, (rows j).form (x - w * lambda₀) (y - w * u₀ ^ 2) (z - w * u₀) 0 = 0 := by
      intro j
      have a := h j
      have b := witness j
      unfold Row.form at *
      linear_combination a - w * b
    simpa only [sub_eq_zero] using first_three hz
  · rintro ⟨rfl,rfl,rfl⟩ j
    have b := witness j
    unfold Row.form at *
    linear_combination w * b

/-- The full complex matrix, with the transport's original normalization
and column order `λ, u², uv, v²`. -/
def matrix : Matrix (Fin 25) (Fin 4) ℂ := fun j k =>
  ![(rows j).r.val, (rows j).s.val, (rows j).t.val, (rows j).w.val] k / denominator

theorem mulVec_zero_iff (v : Fin 4 → ℂ) :
    matrix.mulVec v = 0 ↔
      v 0 = v 3 * lambda₀ ∧ v 1 = v 3 * u₀ ^ 2 ∧ v 2 = v 3 * u₀ := by
  have nz : (denominator : ℂ) ≠ 0 := by norm_num [denominator]
  rw [← kernel_iff, funext_iff]
  refine forall_congr' fun j => ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matrix, Row.form,
    div_mul_eq_mul_div, ← add_div, div_eq_zero_iff, nz, add_assoc]

/-- The three pivot columns are independent and the fourth is in their span. -/
theorem matrix_rank : matrix.rank = 3 := by
  let p : Fin 4 → ℂ := ![lambda₀, u₀ ^ 2, u₀, 1]
  have nz : p ≠ 0 := fun z => one_ne_zero (congrFun z 3 : (1 : ℂ) = 0)
  have eq : LinearMap.ker matrix.mulVecLin = Submodule.span ℂ {p} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_zero_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨v 3, ?_⟩
      funext i
      fin_cases i <;> simp [p,a,b,c]
    · rintro ⟨r,rfl⟩
      simp [p]
  have h := matrix.mulVecLin.finrank_range_add_finrank_ker
  rw [eq, finrank_span_singleton nz, Module.finrank_pi, Fintype.card_fin] at h
  unfold Matrix.rank
  omega

/-- The twenty-five quadratic associativity equations on complex scalars. -/
def Solution (l u v : ℂ) : Prop := matrix.mulVec ![l, u ^ 2, u * v, v ^ 2] = 0

/-- This parametrization includes `v = 0`, when the multiplication on the
nonunit summand is zero. -/
theorem solution_iff (l u v : ℂ) :
    Solution l u v ↔ l = v ^ 2 * lambda₀ ∧ u = v * u₀ := by
  rw [Solution, mulVec_zero_iff]
  change (l = v ^ 2 * lambda₀ ∧ u ^ 2 = v ^ 2 * u₀ ^ 2 ∧ u * v = v ^ 2 * u₀) ↔ _
  constructor
  · rintro ⟨hl,hu,hv⟩
    refine ⟨hl,?_⟩
    by_cases z : v = 0
    · simpa [z] using hu
    apply mul_right_cancel₀ z
    rw [hv]
    ring
  · rintro ⟨hl,rfl⟩
    exact ⟨hl, mul_pow _ _ _, by ring⟩

/-- There is a normalized solution with nonzero cap. -/
theorem normalized : Solution lambda₀ u₀ 1 ∧ lambda₀ ≠ 0 :=
  ⟨by simp [solution_iff], lambda₀_ne_zero⟩

/-- Every nonzero solution is obtained by a unique nonzero rescaling of
the normalized one, and its cap coefficient is nonzero. -/
theorem nonzero_solution {l u v : ℂ} (h : Solution l u v) (nz : (l,u,v) ≠ (0,0,0)) :
    l ≠ 0 ∧ ∃! r : ℂ, r ≠ 0 ∧ (l,u,v) = (r^2 * lambda₀, r * u₀, r) := by
  obtain ⟨rfl, rfl⟩ := (solution_iff _ _ _).mp h
  have hv : v ≠ 0 := by rintro rfl; simp at nz
  exact ⟨mul_ne_zero (pow_ne_zero _ hv) lambda₀_ne_zero, v, ⟨hv, rfl⟩,
    fun r hr => (congrArg (fun t : ℂ × ℂ × ℂ => t.2.2) hr.2).symm⟩

end

end CatLib.MoritaClassification.AlgebraX5
