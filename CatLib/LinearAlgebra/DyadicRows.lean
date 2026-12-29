/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:44:32 +08:00
-/
module

public import CatLib.LinearAlgebra.MultiplicativeRows
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Separation of residual character rows in odd prime rank

A nonconstant dyadic Frobenius orbit of prime period has full length.
If all entries of an orthogonal table are nonzero, some entry must be
moved, since two all-one rows cannot be orthogonal in odd rank.
-/

@[expose] public section
namespace CatLib
open Function Matrix

private theorem injective_of_prime_orbit {p : ℕ} (hp : p.Prime)
    {α : Type*} (f : α → α) (x : Fin p → α) (σ : Equiv.Perm (Fin p))
    (period : σ^p = 1) (act : ∀ i, f (x i) = x (σ i)) {i : Fin p}
    (move : f (x i) ≠ x i) : Function.Injective x := by
  let : Fact p.Prime := ⟨hp⟩
  have iterate (n : ℕ) : f^[n] (x i) = x ((σ ^ n) i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,act,pow_succ',Equiv.Perm.mul_apply]
  have exact_period : minimalPeriod f (x i) = p :=
    minimalPeriod_eq_prime (by change f^[p] (x i) = x i;rw [iterate,period];rfl) move
  let orbit := fun n : Fin p => (σ ^ n.val) i
  have inj : Injective (x ∘ orbit) := by
    intro m n e
    apply Fin.ext
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show m.val < minimalPeriod f (x i) by rw [exact_period];exact m.isLt)
      (show n.val < minimalPeriod f (x i) by rw [exact_period];exact n.isLt)).mp
    rw [iterate,iterate]
    exact e
  have surj := Finite.surjective_of_injective inj.of_comp
  intro j k eq
  obtain ⟨a,rfl⟩ := surj j
  obtain ⟨b,rfl⟩ := surj k
  exact congrArg orbit (inj eq)

/-- A prime Frobenius orbit separates a table unless every entry is
fixed by Frobenius. The latter case can be handled by any independent
test on the base-field rows. -/
theorem dyadic_rows_injective_of_fixed {p : ℕ} (hp : p.Prime)
    {F : Type*} [Field F] (A : Matrix (Fin p) (Fin p) F)
    (σ : Equiv.Perm (Fin p)) (period : σ^p = 1) (act : ∀ i j, A i j ^ 2 = A (σ i) j)
    (fixed : (∀ i j, A i j ^ 2 = A i j) → Function.Injective A) :
    Function.Injective A := by
  by_cases moves : ∀ i j, A i j ^ 2 = A i j
  · exact fixed moves
  push Not at moves
  obtain ⟨i,j,move⟩ := moves
  have inj := injective_of_prime_orbit hp (fun x : F => x^2) (fun i => A i j)
    σ period (fun i => act i j) (i := i) move
  exact fun _ _ eq => inj (congrFun eq j)

/-- An orthogonal table of units in characteristic two, on which
Frobenius acts by a permutation with period dividing the odd prime
rank, has distinct rows. No prior distinctness after reduction is used. -/
theorem dyadic_rows_injective {p : ℕ} (hp : p.Prime) (odd : Odd p)
    {F : Type*} [Field F] [CharP F 2] (A : Matrix (Fin p) (Fin p) F)
    (nz : ∀ i j, A i j ≠ 0) (orth : ∀ i k, i ≠ k → ∑ j, A i j*A k j = 0)
    (σ : Equiv.Perm (Fin p)) (period : σ^p = 1) (act : ∀ i j, A i j ^ 2 = A (σ i) j) :
    Function.Injective A := by
  refine dyadic_rows_injective_of_fixed hp A σ period act fun fixed => ?_
  exfalso
  have ones (i j) : A i j = 1 := by
    apply (IsIdempotentElem.iff_eq_zero_or_one.mp ?_).resolve_left (nz i j)
    rw [isIdempotentElem_iff,← sq,fixed]
  have e := orth ⟨0,hp.pos⟩ ⟨1,hp.one_lt⟩ (by simp)
  simp only [ones,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at e
  exact odd.not_two_dvd_nat ((CharP.cast_eq_zero_iff F 2 p).mp e)
/-- The diagonal pairing of a nonzero row of an invertible orthogonal
matrix cannot vanish, even for a bilinear form in positive characteristic. -/
theorem sum_sq_row_ne_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Matrix ι ι F) (det : A.det ≠ 0) (orth : ∀ i k, i ≠ k → ∑ j, A i j*A k j = 0)
    (i : ι) : ∑ j, A i j ^ 2 ≠ 0 := by
  intro bad
  have eq : A *ᵥ A i = A *ᵥ 0 := by
    rw [mulVec_zero]
    funext k
    change ∑ j, A k j * A i j = 0
    by_cases h : k = i
    · subst k
      simpa only [sq] using bad
    · exact orth k i h
  have zero := Matrix.mulVec_injective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det)) eq
  exact det (Matrix.det_eq_zero_of_row_eq_zero i (fun j => congrFun zero j))

end CatLib
