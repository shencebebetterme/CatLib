/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:14:00 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Sufficiency of Ostrik's coefficient divisibilities

Scale the roots of a monic polynomial by the inverse of a degree-th root
of its constant coefficient. The divisibilities make every coefficient of
the scaled polynomial integral. Its constant coefficient is one, so each
scaled root is a unit in the ring of algebraic integers.
-/
@[expose] public section
noncomputable section
namespace CatLib
open Polynomial
open scoped Polynomial

private theorem integral_unit_of_monic_root {Q : ℂ[X]} (mon : Q.Monic) (one : Q.coeff 0 = 1)
    (coeff : ∀ k, IsIntegral ℤ (Q.coeff k)) {x : ℂ} (root : Q.eval x = 0) :
    IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  let A := integralClosure ℤ ℂ
  let f : A →+* ℂ := algebraMap A ℂ
  have lifts : Q ∈ Polynomial.lifts f := (lifts_iff_coeff_lifts Q).mpr (fun k => ⟨⟨_,coeff k⟩,rfl⟩)
  obtain ⟨q,hq,_,monic⟩ := lifts_and_natDegree_eq_and_monic lifts mon
  have hx : aeval x q = 0 := by rw [aeval_def,eval₂_eq_eval_map]; change (q.map f).eval x = 0; rwa [hq]
  have integral : IsIntegral ℤ x := isIntegral_trans (A := A) x ⟨q,monic,hx⟩
  let y : A := ⟨x,integral⟩
  have constant : q.coeff 0 = 1 := by
    apply Subtype.ext
    exact (coeff_map f 0).symm.trans ((congrArg (fun p : ℂ[X] => p.coeff 0) hq).trans one)
  have ey : q.eval y = 0 := by
    apply Subtype.ext
    change f (q.eval y) = 0
    rw [← eval_map_apply,hq]
    exact root
  have id := congrArg (eval y) (X_mul_divX_add q)
  simp only [eval_add,eval_mul,eval_X,eval_C,constant,ey] at id
  let u : A := -q.divX.eval y
  have inv : x * (u : ℂ) = 1 := congrArg f (show y*u = 1 by dsimp [u]; linear_combination -id)
  exact ⟨integral,(inv_eq_of_mul_eq_one_right inv) ▸ u.property⟩

/-- After normalization by a degree-th root of the constant coefficient,
every root is a unit in the ring of algebraic integers. -/
theorem exists_normalizing_root_of_coeff_dvd {g : ℤ[X]} (mon : g.Monic) (deg : 0 < g.natDegree)
    (nonzero : g.coeff 0 ≠ 0)
    (dvd : ∀ i ≤ g.natDegree, g.coeff 0 ^ i ∣ g.coeff (g.natDegree-i) ^ g.natDegree) :
    ∃ t : ℂ, t ^ g.natDegree = (g.coeff 0 : ℂ) ∧ t ≠ 0 ∧
      ∀ z : ℂ, aeval z g = 0 → IsIntegral ℤ (t⁻¹*z) ∧ IsIntegral ℤ (t⁻¹*z)⁻¹ := by
  let d := g.natDegree
  let c := g.coeff 0
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) deg
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast nonzero
  have tn : t ≠ 0 := by intro h; exact cn (ht.symm.trans (by rw [h,zero_pow deg.ne']))
  let P := g.map (algebraMap ℤ ℂ)
  let Q := P.scaleRoots t⁻¹
  have coeffQ (k) : Q.coeff k = (g.coeff k : ℂ) / t^(d-k) := by
    simp [Q,coeff_scaleRoots,P,d,mon.natDegree_map,div_eq_mul_inv]
  have one : Q.coeff 0 = 1 := by rw [coeffQ,Nat.sub_zero,show t^d = _ from ht,div_self cn]
  have coefficients (k) : IsIntegral ℤ (Q.coeff k) := by
    rw [coeffQ]
    by_cases hk : k ≤ d
    · let i := d-k
      obtain ⟨m,hm⟩ := dvd i (Nat.sub_le ..)
      rw [show g.natDegree-i = k from Nat.sub_sub_self hk] at hm
      have eq : ((g.coeff k : ℂ)/t^i)^d = (m : ℂ) := by
        rw [div_pow,← pow_mul,Nat.mul_comm i d,pow_mul,show t^d = (c : ℂ) from ht,div_eq_iff (pow_ne_zero _ cn)]
        exact_mod_cast (hm.trans (mul_comm _ _))
      apply IsIntegral.of_pow deg
      rw [show g.natDegree-k = i from rfl,eq]
      exact isIntegral_intCast m
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk)]
      simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  have unit (z : ℂ) (h : aeval z g = 0) : IsIntegral ℤ (t⁻¹*z) ∧ IsIntegral ℤ (t⁻¹*z)⁻¹ := by
    apply integral_unit_of_monic_root ((monic_scaleRoots_iff _).mpr (mon.map _)) one coefficients
    rw [scaleRoots_eval_mul,show P.eval z = 0 from (eval₂_eq_eval_map ..).symm.trans h,mul_zero]
  exact ⟨t,ht,tn,unit⟩

/-- The coefficient condition of Ostrik, Lemma 2.7(vi), gives integral
ratios for every pair of roots. Irreducibility is unnecessary here. -/
theorem integral_root_ratios_of_coeff_dvd {g : ℤ[X]} (mon : g.Monic) (deg : 0 < g.natDegree)
    (nonzero : g.coeff 0 ≠ 0)
    (dvd : ∀ i ≤ g.natDegree, g.coeff 0 ^ i ∣ g.coeff (g.natDegree-i) ^ g.natDegree)
    {x y : ℂ} (hx : aeval x g = 0) (hy : aeval y g = 0) : IsIntegral ℤ (x/y) := by
  obtain ⟨_,_,tn,unit⟩ := exists_normalizing_root_of_coeff_dvd mon deg nonzero dvd
  obtain ⟨ix,_⟩ := unit x hx
  obtain ⟨_,iy⟩ := unit y hy
  have result := ix.mul iy
  rwa [← div_eq_mul_inv,mul_div_mul_left _ _ (inv_ne_zero tn)] at result

end CatLib
