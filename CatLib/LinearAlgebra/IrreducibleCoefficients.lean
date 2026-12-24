/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:36:46 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceDensity

/-! # Irreducible matrix coefficients of a tracial star algebra

A density gives a sum of diagonal coefficients on the irreducible
matrix blocks, with the positive weights of the trace. This supplies
the passage from irreducible tests to arbitrary squares in the Schur
criterion of Liu, Palcoux and Wu, Proposition 8.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open scoped ComplexOrder Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  {n : ℕ} (ρ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)

/-- Irreducibility of a unital star representation in orthonormal coordinates. -/
def MatrixIrreducible : Prop :=
  n ≠ 0 ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ a v, v ∈ W → ρ a *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

theorem matrixIrreducible_of_surjective [NeZero n] (s : Function.Surjective ρ) :
    MatrixIrreducible ρ := by
  refine ⟨NeZero.ne _,fun W h => ?_⟩
  by_cases zero : W = ⊥
  · exact Or.inl zero
  right
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  apply top_unique
  intro w _
  obtain ⟨a,ha⟩ := s (vecMulVec w (Pi.single i (v i)⁻¹))
  have m := h a v hv
  rw [ha,vecMulVec_mulVec,single_dotProduct,inv_mul_cancel₀ hi,MulOpposite.op_one,one_smul] at m
  exact m

/-- The positive functional `a ↦ v* ρ(a) v`. -/
def matrixState (v : Fin n → ℂ) : A →ₗ[ℂ] ℂ where
  toFun x := star v ⬝ᵥ ρ x *ᵥ v
  map_add' a b := by rw [map_add,Matrix.add_mulVec,dotProduct_add]
  map_smul' c a := by rw [map_smul,Matrix.smul_mulVec,dotProduct_smul]; rfl

theorem matrixState_star (v : Fin n → ℂ) (x : A) :
    matrixState ρ v (star x) = star (matrixState ρ v x) := by
  change star v ⬝ᵥ ρ (star x) *ᵥ v = star (star v ⬝ᵥ ρ x *ᵥ v)
  rw [map_star,Matrix.star_eq_conjTranspose,dotProduct_mulVec,vecMul_conjTranspose,
    star_star,Matrix.star_dotProduct]

theorem matrixState_square (v : Fin n → ℂ) (x : A) :
    0 ≤ matrixState ρ v (star x * x) := by
  change 0 ≤ star v ⬝ᵥ ρ (star x * x) *ᵥ v
  rw [map_mul,map_star,Matrix.star_eq_conjTranspose,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_conjTranspose,star_star]
  exact dotProduct_star_self_nonneg _

namespace IsPositiveTrace
variable [StarModule ℂ A] [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

include ht in
theorem matrixState_density (v : Fin n → ℂ) :
    ∃ z : A, ∀ a, star v ⬝ᵥ ρ a *ᵥ v = t (star z * z * a) :=
  ht.positive_density (matrixState ρ v) (matrixState_star ρ v) (matrixState_square ρ v)

private theorem column_trace {m : ℕ} (z a : Matrix (Fin m) (Fin m) ℂ) :
    (star z * z * a).trace =
      ∑ j, star ((star z).col j) ⬝ᵥ a *ᵥ (star z).col j := by
  rw [Matrix.trace_mul_cycle,Matrix.trace_mul_cycle,Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc]
  change (∑ k, z j k * (a * star z) k j) = _
  simp only [dotProduct,Pi.star_apply,Matrix.mul_apply,Matrix.mulVec,Matrix.col_apply,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_star]

include ht in
theorem density_decomposition (z : A) :
    ∃ (S : Type) (_ : Fintype S) (d : S → ℕ)
      (π : ∀ s, A →⋆ₐ[ℂ] Matrix (Fin (d s)) (Fin (d s)) ℂ)
      (v : ∀ s, Fin (d s) → ℂ) (w : S → ℝ),
      (∀ s, MatrixIrreducible (π s)) ∧ (∀ s, 0 < w s) ∧
      ∀ a, t (star z * z * a) = ∑ s, (w s : ℂ) * (star (v s) ⬝ᵥ π s a *ᵥ v s) := by
  classical
  obtain ⟨m,d,hd,e,w,hw,h⟩ := ht.exists_starAlgEquiv_matrix_blocks
  let := hd
  let M (i : Fin m) := Matrix (Fin (d i)) (Fin (d i)) ℂ
  let π (i : Fin m) := (Pi.evalStarAlgHom ℂ M i).comp e.toStarAlgHom
  let S := Σ i, Fin (d i)
  have sur (i : Fin m) : Function.Surjective (π i) := by
    intro a
    refine ⟨e.symm (Pi.single i a), ?_⟩
    change e (e.symm _) i = _
    rw [e.apply_symm_apply,Pi.single_eq_same]
  refine ⟨S,inferInstance,fun s => d s.1,fun s => π s.1,
    fun s => (star (e z s.1)).col s.2,fun s => w s.1,
    fun s => matrixIrreducible_of_surjective _ (sur _),fun s => hw _,fun a => ?_⟩
  rw [h,map_mul,map_mul,map_star,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  exact congrArg ((w i : ℂ) * ·) (column_trace (e z i) (e a i))

end IsPositiveTrace
end CatLib
