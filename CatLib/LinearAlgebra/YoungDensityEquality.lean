/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:41:48 +08:00
-/
module

public import CatLib.LinearAlgebra.YoungKernel

/-! # Equality of the three pair densities in Young's inequality

Strictly interior Young exponents give strictly positive weights
in the arithmetic–geometric mean. On the support of the kernel,
equality forces all three pairwise products to coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset
set_option maxHeartbeats 600000

theorem three_density_eq {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : a < 1) (hb : b < 1) (hc : c < 1) (e : a+b+c = 2)
    (eq : x ^ a * y ^ b * z ^ c = (1-a) * (y*z) + (1-b) * (x*z) + (1-c) * (x*y)) :
    y*z = x*y ∧ x*z = x*y := by
  let p := ![1-a,1-b,1-c]
  let v := ![y*z,x*z,x*y]
  have hp (i : Fin 3) (_ : i ∈ univ) : 0 < p i := by
    fin_cases i <;> simp [p] <;> linarith
  have hv (i : Fin 3) (_ : i ∈ univ) : 0 ≤ v i := by
    fin_cases i <;> simp [v] <;> positivity
  have ht : ∑ i, p i = 1 := by simp [p,Fin.sum_univ_succ]; linarith
  suffices w : (∏ i, v i ^ p i) = ∑ i, p i * v i by
    have d := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ p v hp ht hv).mp w
    exact ⟨d 0 (mem_univ _) 2 (mem_univ _),d 1 (mem_univ _) 2 (mem_univ _)⟩
  simp [p,v,Fin.prod_univ_succ,Fin.sum_univ_succ,← add_assoc,
    Real.mul_rpow hy hz,Real.mul_rpow hx hz,Real.mul_rpow hx hy]
  rw [← eq]
  have t (s : ℝ) (hs : 0 ≤ s) (u v q : ℝ) (hu : u < 1) (hv : v < 1)
      (h : q = 1-u+(1-v)) : s^q = s^(1-u)*s^(1-v) := by
    rw [h,Real.rpow_add_of_nonneg hs (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hv.le)]
  rw [t x hx b c a hb hc (by linarith),t y hy a c b ha hc (by linarith),
    t z hz a b c ha hb (by linarith)]
  ring

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {u : I → ℝ} {v : J → ℝ} {w : K → ℝ}
    {T : I → J → K → ℝ} {a b c : ℝ}
    {x : I → ℝ} {y : J → ℝ} {z : K → ℝ}

theorem Marginals.rigid (m : Marginals u v w 1 T)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hw : ∀ k, 0 < w k)
    (ha : a < 1) (hb : b < 1) (hc : c < 1) (eq : a+b+c = 2)
    (hx : Density u x) (hy : Density v y) (hz : Density w z)
    (sat : (∑ k, ∑ i, ∑ j, T i j k * (x i^a * y j^b * z k^c)) = 1)
    (i : I) (j : J) (k : K) (h : T i j k ≠ 0) :
    y j*z k = x i*y j ∧ x i*z k = x i*y j := by
  let f i j k := T i j k * (x i^a * y j^b * z k^c)
  let g i j k := T i j k * ((1-a)*(y j*z k) + (1-b)*(x i*z k) + (1-c)*(x i*y j))
  have le (i j k) : f i j k ≤ g i j k :=
    mul_le_mul_of_nonneg_left (three_density (hx.1 i) (hy.1 j) (hz.1 k) ha.le hb.le hc.le eq)
      (m.nonneg i j k)
  have l : ∑ k, ∑ i, ∑ j, T i j k * (y j*z k) ≤ 1 := by
    simpa using m.densities hu hv hw zero_le_one (a := 0) (b := 1) (c := 1) zero_le_one le_rfl le_rfl (by norm_num) hx hy hz
  have p : ∑ k, ∑ i, ∑ j, T i j k * (x i*z k) ≤ 1 := by
    simpa using m.densities hu hv hw zero_le_one (a := 1) (b := 0) (c := 1) le_rfl zero_le_one le_rfl (by norm_num) hx hy hz
  have r : ∑ k, ∑ i, ∑ j, T i j k * (x i*y j) ≤ 1 := by
    simpa using m.densities hu hv hw zero_le_one (a := 1) (b := 1) (c := 0) le_rfl le_rfl zero_le_one (by norm_num) hx hy hz
  have bnd : ∑ k, ∑ i, ∑ j, g i j k ≤ 1 := by
    refine le_trans ?_ ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ha.le))
      (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hb.le)))
      (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hc.le))).trans_eq (by linarith))
    simp only [mul_sum,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by unfold g; ring)
  have h₁ k i := sum_le_sum (s := univ) (fun j _ => le i j k)
  have h₂ k := sum_le_sum (s := univ) (fun i _ => h₁ k i)
  have q := (sum_eq_sum_iff_of_le (s := univ) (fun k _ => h₂ k)).mp
    (le_antisymm (sum_le_sum fun k _ => h₂ k) (bnd.trans_eq sat.symm)) k (mem_univ _)
  have a₁ := (sum_eq_sum_iff_of_le (fun i _ => h₁ k i)).mp q i (mem_univ _)
  exact three_density_eq (hx.1 i) (hy.1 j) (hz.1 k) ha hb hc eq
    (mul_left_cancel₀ h ((sum_eq_sum_iff_of_le (fun j _ => le i j k)).mp a₁ j (mem_univ _)))

end CatLib.WeightedLp
