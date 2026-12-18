/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:36:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkDenominator

/-! # Small dimensions under the codegree and link constraints -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron

set_option maxHeartbeats 1400000 in
theorem pair_range {A B g n d : ℕ} (pa : 0 < A) (pb : 0 < B) (pg : 0 < g)
    (cop : A.Coprime B) (miss : ¬ A^2 ∣ 4*g) (hn : 1 < n) (dn : n ∣ g)
    (dv : A^2+B^2 ∣ g+g/n) (dd : d^2 ∣ n) (le : A ≤ d*B)
    (lo : 190 ≤ (A^2+B^2)*g) : 312 ≤ (A^2+B^2)*g := by
  by_contra! small
  have a3 : 3 ≤ A := by
    by_contra! h
    apply miss
    exact (show A^2 ∣ 4 by interval_cases A <;> decide).trans (dvd_mul_right _ _)
  have ng := Nat.le_of_dvd pg dn
  let e := g/n
  have en : n*e = g := Nat.mul_div_cancel' dn
  have ep : 0 < e := Nat.div_pos ng (by omega)
  have ne2 : 2*e ≤ g := by nlinarith
  let L := A^2+B^2
  change L ∣ g+e at dv
  change L*g < 312 at small
  have l : L ≤ g+e := Nat.le_of_dvd (by positivity) dv
  have L21 : L ≤ 21 := by
    by_contra! t
    have bound : 15 ≤ g := by omega
    have := Nat.mul_le_mul t bound
    omega
  unfold L at L21 small dv
  have a4 : A ≤ 4 := by nlinarith
  have b3 : B ≤ 3 := by nlinarith
  have dg := dd.trans dn
  have ds := Nat.le_of_dvd pg dg
  interval_cases A
  · have b2 : B ≤ 2 := by
      by_contra! h
      have : B = 3 := by omega
      subst B
      revert cop
      decide
    interval_cases B
    · norm_num at small lo le miss dv
      have d5 : d ≤ 5 := by nlinarith
      interval_cases d <;> norm_num at dg dd
      · omega
      · omega
      have hg : g = 25 := by omega
      have hk : n = 25 := by omega
      unfold e at dv
      rw [hg,hk] at dv
      exact (by decide : ¬ 10 ∣ 25+25/25) dv
    · norm_num at small lo dv
      have pd : 13 ∣ (n+1)*e := by rw [add_mul,one_mul,en]; exact dv
      rcases (show Nat.Prime 13 by decide).dvd_mul.mp pd with a|b
      · have hk : n = 12 := by omega
        subst n
        omega
      omega
  have b2 : B ≤ 2 := by nlinarith
  have b1 : B = 1 := by
    by_contra! h
    have : B = 2 := by omega
    subst B
    revert cop
    decide
  subst B
  norm_num at small le
  have de : d = 4 := by nlinarith
  subst d
  exact miss (dvd_mul_of_dvd_right dg 4)

end CatLib.Frobenius.Tower.Perron
