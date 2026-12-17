/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:13:55 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.Vieta

/-! # The coefficient divisibilities of a d-number

For each root y, the i-th elementary symmetric function of the ratios
x/y is integral. Multiplying over y gives the quotient of powers of
the two coefficients in Ostrik's criterion.
-/

@[expose] public section
namespace CatLib
open Polynomial

private theorem esymm_integral (s : Multiset ℂ) (i : ℕ)
    (int : ∀ x ∈ s, IsIntegral ℤ x) : IsIntegral ℤ (s.esymm i) := by
  unfold Multiset.esymm
  apply IsIntegral.multiset_sum
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hv
  exact IsIntegral.multiset_prod fun x hx => int x (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hu).1 hx)

private theorem product_over_roots_integral (s : Multiset ℂ) (c : ℂ) (i : ℕ)
    (int : ∀ y ∈ s, IsIntegral ℤ (c/y^i)) : IsIntegral ℤ (c^s.card/s.prod^i) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (isIntegral_one : IsIntegral ℤ (1:ℂ))
  | cons y ys ih =>
    rw [Multiset.card_cons,Multiset.prod_cons,pow_succ,mul_pow,
      mul_comm (y^i),← div_mul_div_comm]
    exact (ih fun z hz => int z (Multiset.mem_cons_of_mem hz)).mul (int y (Multiset.mem_cons_self ..))

/-- The forward implication of Ostrik's coefficient criterion, valid for
any monic integer polynomial with nonzero constant coefficient. The
complex roots may be repeated. -/
theorem coeff_dvd_of_integral_root_ratios {g : ℤ[X]} (mon : g.Monic) (nonzero : g.coeff 0 ≠ 0)
    (ratios : ∀ x : ℂ, aeval x g = 0 → ∀ y : ℂ, aeval y g = 0 → IsIntegral ℤ (x/y))
    (i : ℕ) (hi : i ≤ g.natDegree) :
    g.coeff 0 ^ i ∣ g.coeff (g.natDegree-i) ^ g.natDegree := by
  let G := g.map (algebraMap ℤ ℂ)
  let s := G.roots
  let n := g.natDegree
  have degree : G.natDegree=n := natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _
  have card : s.card=n := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans degree
  have root {x : ℂ} (hx : x ∈ s) : aeval x g=0 := by
    simpa [aeval_def,eval₂_eq_eval_map,G] using (mem_roots (mon.map (algebraMap ℤ ℂ)).ne_zero).mp hx
  have int (y : ℂ) (hy : y ∈ s) : IsIntegral ℤ (s.esymm i/y^i) := by
    have h := esymm_integral (s.map (y⁻¹ • ·)) i (fun v hv => by
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hv
      simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using ratios x (root hx) y (root hy))
    rw [← Multiset.pow_smul_esymm] at h
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have prod := product_over_roots_integral s (s.esymm i) i int
  rw [card] at prod
  have coeff : ((g.coeff (n-i):ℤ):ℂ) = (-1)^i*s.esymm i := by
    have v := coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits G) (k := n-i)
      (by rw [degree]; exact Nat.sub_le ..)
    rw [degree,show n-(n-i)=i from Nat.sub_sub_self hi,(mon.map _).leadingCoeff,one_mul] at v
    simpa [s,G] using v
  have constant : ((g.coeff 0:ℤ):ℂ) = (-1)^n*s.prod := by
    have cv := (IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic (mon.map _)
    rw [degree] at cv
    simpa [s,G] using cv
  have value : ((g.coeff (n-i):ℂ)^n/(g.coeff 0:ℂ)^i) = (s.esymm i)^n/s.prod^i := by
    rw [coeff,constant,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i n]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))
  have integral : IsIntegral ℤ (((g.coeff (n-i)^n:ℤ):ℚ)/(g.coeff 0^i:ℤ)) :=
    (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa [value] using prod)
  obtain ⟨z,eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  change (z:ℚ) = ((g.coeff (n-i)^n:ℤ):ℚ)/(g.coeff 0^i:ℤ) at eq
  have nz : ((g.coeff 0^i:ℤ):ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero i nonzero
  exact ⟨z,by exact_mod_cast ((eq_div_iff nz).mp eq).symm.trans (mul_comm ..)⟩

end CatLib
