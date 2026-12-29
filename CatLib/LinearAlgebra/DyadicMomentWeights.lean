/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:36:03 +08:00
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Ring

/-! # Recovery of weights from dyadic power sums

Congruent rows over a maximal ideal above two become closer under
successive squaring. If their residual character matrix is nonsingular,
its entrywise powers stay nonsingular by Frobenius. Applying the adjugate
and Krull's intersection theorem then recovers all the weights.

This gives a finite algebraic version of the limiting argument in Lemma
4.2 of *Grothendieck rings of complex fusion categories: rank 5*
(Hexagon 2611.00986v3).
-/

@[expose] public section
namespace CatLib
open Matrix Finset

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Squaring increases the precision of a congruence in residue
characteristic two by at least one power of the ideal. -/
theorem dyadic_power_sub_mem (P : Ideal R) (two : (2 : R) ∈ P) {a b : R}
    (same : a-b ∈ P) (n : ℕ) : a^(2^n) - b^(2^n) ∈ P^(n+1) := by
  induction n with
  | zero => simpa using same
  | succ n ih =>
    have pos : a^(2^n) + b^(2^n) ∈ P := by
      rw [show a^(2^n) + b^(2^n) = (a^(2^n)-b^(2^n))+2*b^(2^n) by ring]
      exact P.add_mem (Ideal.pow_le_self (Nat.succ_ne_zero n) ih)
        (P.mul_mem_right _ two)
    rw [pow_succ P, pow_succ 2 n, pow_mul, pow_mul, sq_sub_sq, mul_comm (a^(2^n) + b^(2^n))]
    exact Ideal.mul_mem_mul ih pos

/-- Entrywise dyadic powers preserve invertibility of the residual
matrix, since the new determinant is a Frobenius power of the old one. -/
theorem dyadic_det_not_mem (P : Ideal R) [P.IsMaximal] (two : (2 : R) ∈ P)
    (A : Matrix ι ι R) (unit : A.det ∉ P) (n : ℕ) :
    (A.map (fun x => x^(2^n))).det ∉ P := by
  let π := Ideal.Quotient.mk P
  let : CharP (R ⧸ P) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat,map_ofNat] using (show π 2 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr two))
  let F := iterateFrobenius (R ⧸ P) 2 n
  have eq : π.mapMatrix (A.map (fun x => x^(2^n))) = F.mapMatrix (π.mapMatrix A) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,map_pow]
    rfl
  intro bad
  have zero : π (A.map (fun x => x^(2^n))).det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr bad
  rw [RingHom.map_det,eq,← RingHom.map_det,← RingHom.map_det] at zero
  exact pow_ne_zero (2^n) ((Ideal.Quotient.eq_zero_iff_mem).not.mpr unit) zero

/-- An integral system with determinant a residue unit can be cancelled
modulo every power of the ideal. -/
theorem mulVec_mem_ideal_pow (P : Ideal R) [P.IsMaximal] (A : Matrix ι ι R)
    (unit : A.det ∉ P) (x : ι → R) (n : ℕ) (vanish : ∀ i, (A *ᵥ x) i ∈ P^n) :
    ∀ i, x i ∈ P^n := by
  intro i
  have adj : (A.adjugate *ᵥ (A *ᵥ x)) i ∈ P^n :=
    (P^n).sum_mem fun j _ => (P^n).mul_mem_left _ (vanish j)
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at adj
  exact (Ideal.IsMaximal.mul_mem_pow P adj).resolve_left unit

/-- Two congruent nonsingular residual character tables with arbitrarily
close dyadic moments must have the same coefficients, row by row. -/
theorem dyadic_weights_eq [IsNoetherianRing R] [IsDomain R]
    (P : Ideal R) [P.IsMaximal] (two : (2 : R) ∈ P) (A B : Matrix ι ι R)
    (same : ∀ i j, A i j - B i j ∈ P) (unit : A.det ∉ P)
    (u v : ι → R) (c : ℕ)
    (mom : ∀ j (n : ℕ), (∑ i, (A i j ^ (2^n)*u i - B i j ^ (2^n)*v i)) ∈ P^(n-c)) :
    u = v := by
  funext i
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot,← P.iInf_pow_eq_bot_of_isDomain (Ideal.IsMaximal.ne_top inferInstance)]
  apply Ideal.mem_iInf.mpr
  intro k
  let n := k+c
  let M := (A.map (fun x => x^(2^n)))ᵀ
  have invertible : M.det ∉ P := by
    rw [show M = (A.map (fun x => x^(2^n)))ᵀ from rfl,det_transpose]
    exact dyadic_det_not_mem P two A unit n
  apply mulVec_mem_ideal_pow P M invertible (u-v) k _ i
  intro j
  have err : (∑ l, (A l j^(2^n) - B l j^(2^n))*v l) ∈ P^k := by
    refine (P^k).sum_mem fun l _ => (P^k).mul_mem_right _ ?_
    exact Ideal.pow_le_pow_right (by dsimp [n];omega : k ≤ n+1)
      (dyadic_power_sub_mem P two (same l j) n)
  have src : (∑ l, (A l j^(2^n)*u l - B l j^(2^n)*v l)) ∈ P^k := by
    simpa only [n,Nat.add_sub_cancel] using mom j n
  convert (P^k).sub_mem src err using 1
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun l _ => by
    change A l j ^ (2^n)*(u l-v l) = _
    ring

end CatLib
