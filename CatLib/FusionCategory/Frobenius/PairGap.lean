/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:45:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairPrime

/-! # The two numerical candidates between 312 and 490 -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron
set_option maxHeartbeats 1600000

theorem pair_gap {A B g n d : ℕ} (pa : 0 < A) (pb : 0 < B) (pg : 0 < g)
    (cop : A.Coprime B) (miss : ¬ A^2 ∣ 4*g) (hn : 1 < n) (dn : n ∣ g)
    (dv : A^2+B^2 ∣ g+g/n) (dd : d^2 ∣ n) (le : A ≤ d*B)
    (lo : 312 ≤ (A^2+B^2)*g) (small : (A^2+B^2)*g < 490) :
    A = 3 ∧ B = 2 ∧ ((g = 24 ∧ n = 12) ∨ (g = 25 ∧ n = 25)) := by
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
  change L*g < 490 at small
  have l : L ≤ g+e := Nat.le_of_dvd (by positivity) dv
  have lim : L ≤ 27 := by
    by_contra! t
    have bound : 19 ≤ g := by omega
    have := Nat.mul_le_mul t bound
    omega
  unfold L at lim small dv l
  have a5 : A ≤ 5 := by nlinarith
  have b4 : B ≤ 4 := by nlinarith
  have dg := dd.trans dn
  have ds := Nat.le_of_dvd (by omega : 0 < n) dd
  have ge : 4 ≤ n → 4*e ≤ g := fun h => by nlinarith
  have high (sz : 25 ≤ A^2+B^2) : False := by
    have hi : g ≤ 19 := by nlinarith
    have top : A^2+B^2 = g+e := by
      obtain ⟨k,h⟩ := dv
      have k1 : k = 1 := by nlinarith
      rwa [k1,mul_one,eq_comm] at h
    have de : e ∣ A^2+B^2 := by rw [top,← en]; exact dvd_add (dvd_mul_left _ _) (dvd_refl _)
    have a : A^2+B^2 = 25 ∨ A^2+B^2 = 26 := by
      interval_cases A <;> interval_cases B <;> norm_num at sz <;> norm_num at lim <;> decide
    have loe : 6 ≤ e := by omega
    have hie : e ≤ 9 := by omega
    rcases a with h|h <;> rw [h] at de <;> interval_cases e <;> revert de <;> decide
  have h : A^2+B^2 < 25 := lt_of_not_ge high
  have a4 : A ≤ 4 := by nlinarith
  interval_cases A
  · have b2 : B ≤ 2 := by
      have b3 : B ≤ 3 := by nlinarith
      by_contra! h
      have : B = 3 := by omega
      subst B
      revert cop
      decide
    interval_cases B
    · norm_num at small lo le miss dv
      have d6 : d ≤ 6 := by nlinarith
      interval_cases d <;> norm_num at dg dd ds <;> try omega
      have hi : 16*e ≤ g := by nlinarith
      have e3 : e ≤ 3 := by omega
      interval_cases e <;> omega
    norm_num at small lo dv le miss ⊢
    have hi := ge (by nlinarith [show 2 ≤ d by omega])
    have pd : 13 ∣ (n+1)*e := by rw [add_mul,one_mul,en]; exact dv
    rcases (show Nat.Prime 13 by decide).dvd_mul.mp pd with a|b
    · have hk : n = 12 ∨ n = 25 := by omega
      rcases hk with hk|hk <;> rw [hk] at dn <;> omega
    omega
  have b2 : B ≤ 2 := by nlinarith
  have b1 : B = 1 := by
    by_contra! h
    have : B = 2 := by omega
    subst B
    revert cop
    decide
  subst B
  norm_num at small lo dv le
  have hi := ge (by nlinarith)
  have hi' : 16*e ≤ g := by nlinarith [show 16 ≤ n by nlinarith]
  omega

theorem rows_312 (r l : ℕ) (hr : r ≠ 0)
    (dv : (3*r+2*l)^2 ∣ 4*24*(3^2+2^2)^2) : 13 ∣ 3*r+2*l := by
  by_contra bad
  let t := 3*r+2*l
  have cop := (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr bad
  have d : t^2 ∣ 96 := ((cop.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right dv
  have lt := Nat.le_of_dvd (by decide : 0 < 96) d
  have range : t = 1 ∨ t = 2 ∨ t = 4 := by
    have hi : t ≤ 9 := by nlinarith
    interval_cases t <;> norm_num at d <;> decide
  unfold t at range
  omega

theorem no_witness_325 : ¬ ClassWitness 3 2 25 1 := by
  rintro ⟨r,l,lt,bd,dv⟩
  have lo : 2*r-3*l < 13 := by norm_num at bd; nlinarith
  let t := 3*r+2*l
  have bad : ¬ 13 ∣ 3*r+2*l := by omega
  have cop := (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr bad
  have d : t^2 ∣ 100 := ((cop.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right dv
  have h := Nat.le_of_dvd (by decide : 0 < 100) d
  have range : t = 1 ∨ t = 2 ∨ t = 5 ∨ t = 10 := by
    have hi : t ≤ 10 := by nlinarith
    interval_cases t <;> norm_num at d <;> decide
  unfold t at range
  omega

end CatLib.Frobenius.Tower.Perron
