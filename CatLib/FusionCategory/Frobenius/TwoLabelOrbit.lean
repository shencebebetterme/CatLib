/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:04:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TerminalOrbitTest
public import Mathlib.Tactic.LinearCombination

/-! # Two-label orbits of an arbitrary adjoint stage

In a two-label orbit the row and column eigenvector identities force
the signed action of every actor to be symmetric. The ratio r satisfies
r² − k r − 1 = 0 where k is the diagonal difference divided by the
off-diagonal entry. Clearing its denominator only costs its square.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory FusionCenter BalancedCover Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "M" => signedCoefficient C
local notation "I" => SimpleClass C

private theorem two_terms {x y : I} (ne : x ≠ y) (f : I → ℂ)
    (h : ∀ j, f j ≠ 0 → j = x ∨ j = y) : ∑ j, f j = f x + f y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    Finset.sum_eq_single_of_mem y (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)]
  intro j hj neq
  by_contra nz
  exact (h j nz).elim (Finset.mem_erase.mp hj).1 neq

theorem two_label_equation {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ha : a ∈ (B).upperCentralSeries n) :
    M a x y = M a y x ∧
    (M a x y : ℂ) * ((d y / d x) ^ 2 - 1) =
      ((M a y y : ℂ) - M a x x) * (d y / d x) := by
  have w := signed_weights C
  have hy : y ∈ piece C n x := by rw [pair]; simp
  have inside (j : I) (h : j ∈ piece C n x) : j = x ∨ j = y := by
    rw [pair] at h
    exact h
  have r := w.row a x
  have c := w.col a x
  have t := w.row a y
  rw [two_terms ne _ (fun j h => inside j ⟨a,ha,w.support _ _ _ (left_ne_zero_of_mul h)⟩)] at r
  rw [two_terms ne _ (fun j h => inside j (back (B) (closed_stage (B) n)
    ⟨a,ha,w.support _ _ _ (left_ne_zero_of_mul h)⟩))] at c
  rw [two_terms ne _ (fun j h => inside j (trans (B) (closed_stage (B) n) hy
    ⟨a,ha,w.support _ _ _ (left_ne_zero_of_mul h)⟩))] at t
  have sym : M a x y = M a y x := by
    have q := mul_right_cancel₀ (w.nonzero y) (add_left_cancel (r.trans c.symm))
    exact_mod_cast q
  refine ⟨sym,?_⟩
  rw [← sym] at t
  field_simp [w.nonzero x]
  linear_combination d y * r - d x * t

theorem two_label_scaled_integral {r : ℂ} {b c m k : ℤ} (nb : b ≠ 0)
    (eq : (b : ℂ) * (r^2 - 1) = (c : ℂ) * r) (cancel : m*c = b*k) :
    IsIntegral ℤ ((m : ℂ) * r) := by
  let P : ℤ[X] := X^2 - Polynomial.C k * X - Polynomial.C (m^2)
  have mon : P.Monic := by dsimp [P]; monicity <;> norm_num
  refine ⟨P,mon,?_⟩
  change aeval ((m : ℂ) * r) P = 0
  simp only [P,map_sub,map_pow,map_mul,aeval_X,aeval_C,algebraMap_int_eq]
  have e : (m : ℂ)*c = (b : ℂ)*k := by exact_mod_cast cancel
  apply mul_left_cancel₀ (show (b : ℂ) ≠ 0 by exact_mod_cast nb)
  linear_combination (m : ℂ)^2 * eq + (m : ℂ) * r * e

/-- If the diagonal difference is divisible by the off-diagonal entry,
the conclusion holds with m = 1. In general it suffices to absorb
the square of the reduced denominator in the mass of the unit orbit. -/
theorem two_label_quotient {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ha : a ∈ (B).upperCentralSeries n)
    (nb : M a x y ≠ 0) (m : ℤ) (nm : m ≠ 0)
    (clear : M a x y ∣ m * (M a y y - M a x x))
    (absorb : IsIntegral ℤ (weight C n (fusionUnitClass ℂ) / (m : ℂ)^2))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (weight C n (fusionUnitClass ℂ) * weight C n x / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨k,hk⟩ := clear
  have q := (two_label_equation ne pair ha).2
  rw [← Int.cast_sub] at q
  have h := two_label_scaled_integral nb q hk
  have sum : weight C n x = d x ^ 2 + d y ^ 2 := by
    rw [weight,mass,pair,Finset.sum_filter]
    apply (two_terms ne _ ?_).trans
    · simp
    · intro j hj
      by_contra e
      exact hj (ite_eq_right e)
  have h₁ := absorb.mul (((isIntegral_intCast m).pow 2).add (h.pow 2))
  rw [sum,norm_eq C s]
  convert h₁ using 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast nm
  field_simp [hm,(signed_weights C).nonzero x]

/-- A unit in the quadratic order gives integral ratios in both directions. -/
theorem two_label_units {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ha : a ∈ (B).upperCentralSeries n)
    (nb : M a x y ≠ 0) (dvd : M a x y ∣ M a y y - M a x x) :
    IsIntegral ℤ (d y / d x) ∧ IsIntegral ℤ (d x / d y) := by
  obtain ⟨k,hk⟩ := dvd
  have q := (two_label_equation ne pair ha).2
  rw [← Int.cast_sub] at q
  have h : IsIntegral ℤ (d y / d x) := by
    simpa using (two_label_scaled_integral (m := 1) nb q ((one_mul _).trans hk))
  refine ⟨h,?_⟩
  have b : (M a x y : ℂ) ≠ 0 := by exact_mod_cast nb
  rw [hk,Int.cast_mul,mul_assoc] at q
  have e := mul_left_cancel₀ b q
  have inv : d x / d y = d y / d x - k := by
    rw [← inv_div]
    apply inv_eq_of_mul_eq_one_right
    linear_combination e
  rw [inv]
  exact h.sub (isIntegral_intCast k)

/-- A necessary divisibility obstruction on a two-label orbit. -/
def PairObstruction (n : ℕ) (x : I) : Prop :=
  ∀ y a, x ≠ y → piece C n x = {x,y} → a ∈ (B).upperCentralSeries n →
    M a x y ≠ 0 → ¬ M a x y ∣ M a y y - M a x x

theorem pair_obstruction_of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (n : ℕ) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    PairObstruction n x := by
  intro y a ne pair ha nb dvd
  obtain ⟨j,hj,b⟩ := (obstruction_of_failure s x n fail).meets x
  rw [pair] at hj
  rcases (show j = x ∨ j = y from hj) with rfl | rfl
  · exact (obstruction_of_failure s _ n fail).outside b
  exact b (two_label_units ne pair ha nb dvd).1

end CatLib.Frobenius.Tower
