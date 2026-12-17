/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:55:11 +08:00
-/
module

public import CatLib.NumberTheory.DNumberTraceNorm

/-! # Divisibility between two d-numbers from their absolute norms

For two d-numbers, the norm comparison used in the finite search is
equivalent to the integrality of the quotient. The normalizing roots in
Ostrik's proof reduce the converse to divisibility between rational integers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial
open scoped Polynomial

private theorem normalizing_root {p : ℤ[X]} (mon : p.Monic) (deg : 0 < p.natDegree)
    (nc : p.coeff 0 ≠ 0) (coeff : OstrikCoefficientCriterion p) {z : ℂ} (root : aeval z p = 0) :
    ∃ t : ℂ, t^p.natDegree = (p.coeff 0 : ℂ) ∧ t ≠ 0 ∧
      IsIntegral ℤ (t⁻¹*z) ∧ IsIntegral ℤ (t⁻¹*z)⁻¹ := by
  obtain ⟨t,ht,nt,unit⟩ := exists_normalizing_root_of_coeff_dvd mon deg nc (fun i hi => by
    cases i with
    | zero => simp
    | succ i => exact coeff _ (Nat.succ_pos _) hi)
  exact ⟨t,ht,nt,unit z root⟩

/-- Two monic polynomials passing Ostrik's coefficient tests give integral
quotients of all pairs of roots if their constant terms pass the norm test.
The polynomials may be reducible and may have different degrees. -/
theorem integral_div_of_monic_ostrik {p q : ℤ[X]} (pm : p.Monic) (qm : q.Monic)
    (np : 0 < p.natDegree) (nq : 0 < q.natDegree) (cp : p.coeff 0 ≠ 0) (cq : q.coeff 0 ≠ 0)
    (pTest : OstrikCoefficientCriterion p) (qTest : OstrikCoefficientCriterion q)
    (dvd : (q.coeff 0).natAbs ^ p.natDegree ∣ (p.coeff 0).natAbs ^ q.natDegree)
    {x y : ℂ} (rx : aeval x p = 0) (ry : aeval y q = 0) : IsIntegral ℤ (x/y) := by
  obtain ⟨u,hu,nu,ix,_⟩ := normalizing_root pm np cp pTest rx
  obtain ⟨v,hv,nv,_,iy⟩ := normalizing_root qm nq cq qTest ry
  rw [←Int.natAbs_pow,←Int.natAbs_pow,Int.natAbs_dvd_natAbs] at dvd
  obtain ⟨k,hk⟩ := dvd
  let n := p.natDegree
  let m := q.natDegree
  have t : (u/v)^(n*m) = (k : ℂ) := by
    rw [div_pow,pow_mul,Nat.mul_comm n m,pow_mul,hu,hv,div_eq_iff]
    · exact_mod_cast (hk.trans (mul_comm _ _))
    · rw [←hv]
      exact pow_ne_zero _ (pow_ne_zero _ nv)
  have norm : IsIntegral ℤ (u/v) := IsIntegral.of_pow (Nat.mul_pos np nq) (t ▸ isIntegral_intCast k)
  have eq : (u/v)*(u⁻¹*x)*(v⁻¹*y)⁻¹=x/y := by
    by_cases ny : y=0
    · simp [ny]
    · field_simp
  exact eq ▸ (norm.mul ix).mul iy

private theorem minpoly_constant_ne_zero {z : ℂ} (int : IsIntegral ℤ z) (nz : z ≠ 0) :
    (minpoly ℤ z).coeff 0 ≠ 0 := by
  have v := minpoly.coeff_zero_ne_zero (int.tower_top (A := ℚ)) nz
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int,coeff_map] at v
  exact fun a => v (by rw [a,map_zero])

/-- The exact integral-quotient test for two d-numbers of possibly
different degrees. Only the denominator must be nonzero. -/
theorem isIntegral_div_iff_dNumber_norm_dvd {x y : ℂ} (dx : IsDNumber x) (dy : IsDNumber y)
    (ny : y ≠ 0) : IsIntegral ℤ (x/y) ↔
      ((minpoly ℤ y).coeff 0).natAbs ^ (minpoly ℤ x).natDegree ∣
        ((minpoly ℤ x).coeff 0).natAbs ^ (minpoly ℤ y).natDegree := by
  refine ⟨dy.minpoly_norm_dvd_of_quotient ny dx.choose,?_⟩
  intro dvd
  by_cases nx : x=0
  · simpa only [nx,zero_div] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
  exact integral_div_of_monic_ostrik (minpoly.monic dx.choose) (minpoly.monic dy.choose)
    (minpoly.natDegree_pos dx.choose) (minpoly.natDegree_pos dy.choose)
    (minpoly_constant_ne_zero dx.choose nx) (minpoly_constant_ne_zero dy.choose ny)
    ((isDNumber_iff_minpoly_coeff_dvd dx.choose).mp dx) ((isDNumber_iff_minpoly_coeff_dvd dy.choose).mp dy)
    dvd (minpoly.aeval ℤ x) (minpoly.aeval ℤ y)

end CatLib
