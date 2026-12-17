/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveTrace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Matrix blocks of finite-dimensional algebras with positive trace -/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

/-- Pull the regular representation's trace inner product back along a linear embedding. -/
@[instance_reducible] private def traceInner {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : V →ₗ[ℂ] A) (hj : Function.Injective j) : InnerProductSpace.Core ℂ V where
  inner x y := t (star (j x) * j y)
  conj_inner_symm x y := by
    change star (t _) = _
    rw [← ht.2.1, star_mul, star_star]
  re_inner_nonneg x := by
    by_cases h : j x = 0
    · simp [h]
    obtain ⟨r, hr, eq⟩ := ht.2.2 (star (j x)) (by simpa using h)
    rw [star_star] at eq
    simpa [eq] using hr.le
  add_left x y z := by simp [add_mul]
  smul_left x y r := by simp [Algebra.smul_mul_assoc, smul_eq_mul]
  definite x hx := by
    by_contra hn
    have h : j x ≠ 0 := fun h => hn (hj (h.trans j.map_zero.symm))
    obtain ⟨r, hr, eq⟩ := ht.2.2 (star (j x)) (by simpa using h)
    rw [star_star, hx] at eq
    exact hr.ne' (Complex.ofReal_eq_zero.mp eq.symm)

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
open scoped Matrix

private def column (i : Fin n) : (Fin (d i) → ℂ) →ₗ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ where
  toFun v := Matrix.of fun a b => if b = 0 then v a else 0
  map_add' v w := by ext a b; by_cases h : b = 0 <;> simp [h]
  map_smul' r v := by ext a b; by_cases h : b = 0 <;> simp [h]

private theorem mul_column (i : Fin n) (m : Matrix (Fin (d i)) (Fin (d i)) ℂ) (v : Fin (d i) → ℂ) :
    m * column i v = column i (m *ᵥ v) := by
  ext a b
  by_cases h : b = 0 <;> simp [column, Matrix.mul_apply, Matrix.mulVec, dotProduct, h]

include ht in
omit [FiniteDimensional ℂ A] [∀ i, NeZero (d i)] in
private theorem orthonormalRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (e : A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (i : Fin n) (j : V →ₗ[ℂ] A) (hj : Function.Injective j)
    (rep : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Module.End ℂ V)
    (hdim : Module.finrank ℂ V = d i) (action : ∀ a x, j (rep (e a i) x) = a * j x) :
    ∃ f : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ,
      ∀ a : A, f (e (star a) i) = star (f (e a i)) := by
  let core := traceInner ht j hj
  let : InnerProductSpace.Core ℂ V := core
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hdim)
  refine ⟨rep.trans (LinearMap.toMatrixOrthonormal b).toAlgEquiv, fun a => ?_⟩
  have adj : rep (e (star a) i) = LinearMap.adjoint (rep (e a i)) := by
    apply (LinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    change t (star (j (rep (e (star a) i) x)) * j y) = t (star (j x) * j (rep (e a i) y))
    rw [action, action, star_mul, star_star, mul_assoc]
  exact (congrArg (LinearMap.toMatrixOrthonormal b) adj).trans
    (map_star (LinearMap.toMatrixOrthonormal b) _)

include ht in
omit [FiniteDimensional ℂ A] in
/-- Choose orthonormal coordinates on one simple module for the trace inner product. -/
private theorem orthonormalBlock (e : A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) (i : Fin n) :
    ∃ f : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ,
      ∀ a : A, f (e (star a) i) = star (f (e a i)) := by
  let V := Fin (d i) → ℂ
  let j : V →ₗ[ℂ] A := e.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun k => Matrix (Fin (d k)) (Fin (d k)) ℂ) i ∘ₗ column i
  have hj : Function.Injective j := by
    intro x y h
    have hh := congrArg (fun b : A => e b i) h
    have hc : column i x = column i y := by simpa [j] using hh
    exact funext fun a => by simpa [column] using congrArg (fun m => m a 0) hc
  have action (a : A) (x : V) : j ((e a i) *ᵥ x) = a * j x := by
    apply e.injective
    simp [j]
    rw [← Pi.single_mul_right, mul_column]
  exact orthonormalRepresentation ht e i j hj Matrix.toLinAlgEquiv'
    (Module.finrank_fin_fun ℂ) action

include ht in
/-- In matrix coordinates a cyclic positive trace is a positive weighted sum of ordinary traces. -/
theorem exists_trace_weights (e : A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ a, t a = ∑ i, (w i : ℂ) * (e a i).trace := by
  classical
  let T (i : Fin n) : Matrix (Fin (d i)) (Fin (d i)) ℂ →ₗ[ℂ] ℂ :=
    t ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun k => Matrix (Fin (d k)) (Fin (d k)) ℂ) i
  have cyclic (i) (x y : Matrix (Fin (d i)) (Fin (d i)) ℂ) : T i (x * y) = T i (y * x) := by
    simp only [T, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.single_apply,
      Pi.single_mul, map_mul, ht.1]
  have pos (i : Fin n) : ∃ r : ℝ, 0 < r ∧ T i (Matrix.single 0 0 1) = (r : ℂ) := by
    apply ht.positive_of_idempotent
    · change e.symm _ * e.symm _ = e.symm _
      simp only [LinearMap.single_apply]
      rw [← map_mul, ← Pi.single_mul]
      simp
    · intro h
      have h' := congrArg (fun a : A => e a i 0 0) h
      simp at h'
  choose w hw hdiag using pos
  refine ⟨w, hw, fun a => ?_⟩
  have block (i : Fin n) (m : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
      T i m = (w i : ℂ) * m.trace := by
    have unit (j k : Fin (d i)) : T i (Matrix.single j k 1) = if j = k then (w i : ℂ) else 0 := by
      by_cases h : j = k
      · subst k
        simpa [hdiag] using cyclic i (Matrix.single j 0 1) (Matrix.single 0 j 1)
      · simpa [h, Matrix.single_mul_single_of_ne (1 : ℂ) j k j (Ne.symm h) 1] using
          cyclic i (Matrix.single j j 1) (Matrix.single j k 1)
    calc
      T i m = ∑ j, ∑ k, T i (m j k • Matrix.single j k (1 : ℂ)) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single m]
        simp [Matrix.smul_single, smul_eq_mul]
      _ = (w i : ℂ) * m.trace := by
        simp only [map_smul, unit, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  calc
    t a = (t ∘ₗ e.symm.toLinearMap) (∑ i, Pi.single i (e a i)) := by rw [Finset.univ_sum_single]; simp
    _ = ∑ i, T i (e a i) := by rw [map_sum]; rfl
    _ = _ := Finset.sum_congr rfl fun i _ => block i _

include ht in
/-- EGNO 3.7.3. A finite-dimensional complex algebra with positive trace decomposes
as a star algebra into matrix blocks with positive multiples of their ordinary traces. -/
theorem exists_starAlgEquiv_matrix_blocks :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ (e : A ≃⋆ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) (w : Fin n → ℝ),
        (∀ i, 0 < w i) ∧ ∀ a, t a = ∑ i, (w i : ℂ) * (e a i).trace := by
  classical
  let := ht.isSemisimpleRing
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  let := hd
  choose f hf using orthonormalBlock ht e
  let g := e.trans (AlgEquiv.piCongrRight f)
  let s : A ≃⋆ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    StarAlgEquiv.ofAlgEquiv g (fun a => funext fun i => hf i a)
  obtain ⟨w, hw, h⟩ := ht.exists_trace_weights g
  exact ⟨n, d, hd, s, w, hw, h⟩
end CatLib.IsPositiveTrace
