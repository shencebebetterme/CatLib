/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:20:41 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryBasisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Tuple.Basic

/-! # Orthonormal bases for Hermitian forms over finite fields

The second argument is linear and the first is conjugate-linear.
A nontrivial involution gives a vector of nonzero norm without dividing
by two. Surjectivity of the field norm lets us normalize it and pass
to the orthogonal complement. The proof works in every characteristic.
-/

public section
namespace CatLib.Unitary

open Module

variable {F V : Type*} [Field F] [StarRing F] [AddCommGroup V] [Module F V]

private def rightForm (B : V → V → F)
    (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (smul : ∀ x y (a : F), B x (a • y) = a * B x y) (x : V) : V →ₗ[F] F where
  toFun := B x
  map_add' := add x
  map_smul' a y := smul x y a

variable [Finite F] {Q : ℕ} (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2)
    (star_pow : ∀ x : F, star x = x ^ Q)
    (B : V → V → F) (add : ∀ x y z, B x (y + z) = B x y + B x z)
    (smul : ∀ x y (a : F), B x (a • y) = a * B x y)
    (herm : ∀ x y, B y x = star (B x y))
    (nd : ∀ x, (∀ y, B x y = 0) → x = 0)

include hq card star_pow add smul herm nd

/-- Any nonzero nondegenerate Hermitian space over a finite quadratic
field contains a vector of norm one. -/
theorem exists_unit_vector [Nontrivial V] : ∃ e, B e e = 1 := by
  have left (x y : V) (a : F) : B (a • x) y = star a * B x y := by
    rw [herm y (a • x), smul, star_mul, ← herm y x, mul_comm]
  obtain ⟨v, ne⟩ : ∃ v, B v v ≠ 0 := by
    by_contra! diag
    have skew (x y : V) : B x y + B y x = 0 := by
      have h := diag (x + y)
      rw [add, herm x (x + y), herm y (x + y), add, add, diag, diag, zero_add, add_zero,
        ← herm x y, ← herm y x, add_comm] at h
      exact h
    obtain ⟨a, ha⟩ := exists_not_fixed hq card star_pow
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    apply hx
    refine nd x fun y => ?_
    have h := skew x (a • y)
    rw [smul, left, eq_neg_of_add_eq_zero_left (skew y x), mul_neg, ← sub_eq_add_neg,
      ← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm ha))
  obtain ⟨c, hc⟩ := exists_norm_eq hq card star_pow
    (show star (B v v)⁻¹ = (B v v)⁻¹ by rw [star_inv₀, ← herm v v])
  exact ⟨c • v, by rw [left, smul, ← mul_assoc, hc, inv_mul_cancel₀ ne]⟩

variable [FiniteDimensional F V] {n : ℕ}

omit [Finite F] hq card star_pow in
/-- The orthogonal complement of a unit vector is nondegenerate of codimension one. -/
theorem exists_complement (dim : Module.finrank F V = n + 1) (e : V) (unit : B e e = 1) :
    ∃ W : Submodule F V, (∀ x : V, x ∈ W ↔ B e x = 0) ∧ Module.finrank F W = n ∧
      ∀ x : W, (∀ y : W, B x.val y.val = 0) → x = 0 := by
  let f := rightForm B add smul e
  have fe : f e = 1 := unit
  have onto : Function.Surjective f := fun c => ⟨c • e, by rw [map_smul, fe, smul_eq_mul, mul_one]⟩
  let W := LinearMap.ker f
  have size : Module.finrank F W = n := by
    have eq := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self, dim] at eq
    exact Nat.add_left_cancel (eq.trans (Nat.add_comm n 1))
  have right (x : W) : B e x.val = 0 := x.property
  have left (x : W) : B x.val e = 0 := by rw [herm, right, star_zero]
  have nondeg (x : W) (h : ∀ y : W, B x.val y.val = 0) : x = 0 := by
    apply Subtype.ext
    apply nd
    intro y
    have mem : y - f y • e ∈ W := LinearMap.mem_ker.mpr
      (by rw [map_sub, map_smul, fe, smul_eq_mul, mul_one, sub_self])
    have eq : rightForm B add smul x.val (y - f y • e) = 0 := h ⟨_, mem⟩
    rw [map_sub, map_smul, show rightForm B add smul x.val e = 0 from left x,
      smul_zero, sub_zero] at eq
    exact eq
  exact ⟨W, fun _ => Iff.rfl, size, nondeg⟩

private theorem orthonormal_family (dim : Module.finrank F V = n) :
    ∃ b : Fin n → V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  induction n generalizing V with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < Module.finrank F V by omega)
    obtain ⟨e, unit⟩ := exists_unit_vector hq card star_pow B add smul herm nd
    obtain ⟨W, mem, size, nondeg⟩ := exists_complement B add smul herm nd dim e unit
    have right (x : W) : B e x.val = 0 := (mem _).mp x.property
    have left (x : W) : B x.val e = 0 := by rw [herm, right, star_zero]
    obtain ⟨b, ortho⟩ := ih (fun x y : W => B x.val y.val)
      (fun x y z => add x.val y.val z.val) (fun x y => smul x.val y.val)
      (fun x y => herm x.val y.val) nondeg size
    refine ⟨Fin.cons e (fun i => (b i).val), ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ, unit, right, left, ortho, Fin.succ_inj,
        Fin.succ_ne_zero, fun i : Fin n => (Fin.succ_ne_zero i).symm, ↓reduceIte]

/-- An orthonormal basis of the specified dimension, indexed by Fin n. -/
theorem exists_orthonormal_basis (dim : Module.finrank F V = n) :
    ∃ b : Module.Basis (Fin n) F V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, ortho⟩ := orthonormal_family hq card star_pow B add smul herm nd dim
  have independent : LinearIndependent F b := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i => ?_
    have h := congrArg (rightForm B add smul (b i)) zero
    rw [map_zero, map_sum] at h
    have eval (j : Fin n) : rightForm B add smul (b i) (b j) =
        if i = j then 1 else 0 := ortho i j
    simpa [map_smul, eval] using h
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' b independent (by rw [Fintype.card_fin, dim]),
    ?_⟩
  simpa using ortho

end CatLib.Unitary
