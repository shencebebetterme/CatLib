/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:16:51 +08:00
-/
module

public import CatLib.FusionRing.Dimension.PositiveModulePerron

/-! # Coefficient bounds for a based action without indecomposability

The sum of the nonnegative action matrices is symmetric. Its square is
bounded coefficientwise by a fixed multiple of that sum, so every diagonal
entry and then every off-diagonal entry has a bound depending only on the
acting ring. The rank of the module can be arbitrary.
-/

@[expose] public section
namespace CatLib.PositiveBasis
open Finset Module
variable {I A J : Type*} [Ring A] [Fintype I] [Fintype J] [DecidableEq J]
  (B : PositiveBasis I A) (F : A →+* Matrix J J ℤ)

/-- A uniform bound on every entry of a positive matrix action having
self-adjoint total action. No irreducibility or fixed-rank bound is required. -/
theorem matrix_entry_le_of_symmetric_sum
    (nonneg : ∀ i a b, 0 ≤ F (B.basis i) a b)
    (symm : (F (∑ i, B.basis i)).IsSymm) (i : I) (a b : J) :
    F (B.basis i) a b ≤ (PositiveModuleBasis.tableBound B : ℤ) := by
  classical
  let s := ∑ i, B.basis i
  let P := F s
  let n : ℕ := ∑ i, (B.basis.repr (s*s) i).natAbs
  have entry (a b : J) : P a b = ∑ t, F (B.basis t) a b := by
    dsimp [P,s]
    rw [map_sum, Matrix.sum_apply]
  have pos (a b : J) : 0 ≤ P a b := (entry a b).symm ▸ sum_nonneg (fun t _ => nonneg t a b)
  have bound (t : I) : B.basis.repr (s*s) t ≤ (n : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast (single_le_sum
      (s := (univ : Finset I)) (f := fun i => (B.basis.repr (s*s) i).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ t)))
  have pp (a b : J) : (P*P) a b ≤ n * P a b := by
    calc
      (P*P) a b = ∑ t, B.basis.repr (s*s) t * F (B.basis t) a b := by
        change (F s * F s) a b = _
        rw [← map_mul]
        conv_lhs => rw [← B.basis.sum_repr (s*s),map_sum,Matrix.sum_apply]
        apply sum_congr rfl
        intro t _
        rw [map_zsmul]
        change B.basis.repr (s*s) t • (F (B.basis t) a b) = _
        simp
      _ ≤ ∑ t, (n : ℤ) * F (B.basis t) a b :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (bound t) (nonneg t a b)
      _ = n * P a b := by rw [entry,Finset.mul_sum]
  have square (a b : J) : (P a b)^2 ≤ (P*P) a a := by
    have e : P b a = P a b := congrFun (congrFun symm a) b
    simpa [Matrix.mul_apply,pow_two,e] using Finset.single_le_sum (s := (univ : Finset J))
      (f := fun j => P a j * P j a) (fun j _ => _root_.mul_nonneg (pos a j) (pos j a)) (mem_univ b)
  have diag (a : J) : P a a ≤ n := by
    by_contra! h
    have := (square a a).trans (pp a a)
    nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (Nat.cast_nonneg n) h)]
  have lim : (P a b)^2 ≤ (n:ℤ)^2 := (square a b).trans <| (pp a a).trans <| by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (diag a) (Nat.cast_nonneg _)
  have hval : F (B.basis i) a b ≤ P a b := by
    rw [entry]
    exact single_le_sum (fun t _ => nonneg t a b) (mem_univ i)
  change _ ≤ ((n^2 : ℕ) : ℤ)
  push_cast
  exact hval.trans ((Int.le_self_sq _).trans lim)

end CatLib.PositiveBasis
