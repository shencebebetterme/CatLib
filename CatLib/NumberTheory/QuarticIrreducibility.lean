/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:08:32 +08:00
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Small-degree irreducibility certificates

A monic quartic without a root can only split as two monic quadratics.
The four coefficient equations give a finite test over a residue field.
-/

@[expose] public section
namespace CatLib
open Polynomial

/-- The coefficients of a monic quartic do not arise as the product
of two monic quadratics. The inputs are in descending order. -/
def NoQuadraticPair {K : Type*} [CommRing K] (a b c d : K) : Prop :=
  ∀ w x y z : K, ¬ (a = w + y ∧ b = x + w*y + z ∧ c = x*y + w*z ∧ d = x*z)

theorem quartic_irreducible {K : Type*} [Field K] {q : K[X]} (h : q.Monic)
    (deg : q.natDegree = 4) (root : ∀ x, ¬ q.IsRoot x)
    (pairs : NoQuadraticPair (q.coeff 3) (q.coeff 2) (q.coeff 1) (q.coeff 0)) :
    Irreducible q := by
  refine h.irreducible_iff_natDegree'.mpr ⟨?_,?_⟩
  · rintro rfl
    simp at deg
  intro f g hf hg eq small
  rw [deg,Finset.mem_Ioc] at small
  have total := deg
  rw [← eq,hf.natDegree_mul hg] at total
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with one|two
  · obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one (p := g)
      (by rw [degree_eq_natDegree hg.ne_zero,one];rfl)
    apply root x
    rw [IsRoot,← eq,eval_mul,hx,mul_zero]
  have two' : f.natDegree = 2 := by omega
  have f₂ := hf.coeff_natDegree
  have g₂ := hg.coeff_natDegree
  rw [two'] at f₂
  rw [two] at g₂
  have f₃ : f.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g₃ : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  apply pairs (f.coeff 1) (f.coeff 0) (g.coeff 1) (g.coeff 0)
  rw [← eq]
  have mul (k : ℕ) : (f*g).coeff k = ∑ i ∈ Finset.range (k+1), f.coeff i * g.coeff (k-i) := by
    rw [coeff_mul]; exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) k
  norm_num [mul,Finset.sum_range_succ,
    f₂,g₂,f₃,g₃]

/-- Certify an integral monic polynomial of degree at most four
by checking the coefficients and the roots modulo one prime. -/
theorem irreducible_mod_prime {q : ℤ[X]} (h : q.Monic)
    (deg : q.natDegree ∈ Finset.Icc 1 4) (p : ℕ) [Fact p.Prime]
    (root : ∀ x : ZMod p, eval₂ (Int.castRingHom (ZMod p)) x q ≠ 0)
    (pairs : q.natDegree = 4 → NoQuadraticPair (K := ZMod p)
      (q.coeff 3) (q.coeff 2) (q.coeff 1) (q.coeff 0)) : Irreducible q := by
  let φ := Int.castRingHom (ZMod p)
  apply h.irreducible_of_irreducible_map φ _
  have nr (x) : ¬ (q.map φ).IsRoot x := by
    simpa only [IsRoot,eval_map] using root x
  by_cases four : q.natDegree = 4
  · refine quartic_irreducible (h.map φ) ((h.natDegree_map φ).trans four) nr ?_
    simp only [coeff_map]
    exact pairs four
  apply irreducible_of_degree_le_three_of_not_isRoot _ nr
  rw [h.natDegree_map,Finset.mem_Icc]
  rw [Finset.mem_Icc] at deg
  omega

end CatLib
