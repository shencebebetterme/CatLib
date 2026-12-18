/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:26:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairWitness

/-! # A prime sum of squares in the two-label test -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron

theorem class_witness_prime {A B g : ℕ} (pb : 0 < B) (ba : B < A)
    (prime : (A^2+B^2).Prime) (pg : 0 < g) (small : g ≤ A^2+B^2)
    (witness : ClassWitness A B g 1) : A^2 ∣ 4*g := by
  obtain ⟨r,l,lt,bd,dv⟩ := witness
  let p := A^2+B^2
  let t := A*r+B*l
  let w := B*r-A*l
  have pos : 0 < A := by omega
  have pr : 0 < r := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt lt)
  have pt : 0 < t := by unfold t; positivity
  have cop : p.Coprime A := prime.coprime_iff_not_dvd.mpr fun h =>
    (show A < A^2+B^2 by nlinarith).not_ge (Nat.le_of_dvd pos h)
  have no : ¬ p ∣ t := by
    intro h
    have id : A*w + p*l = B*t := by
      have eq : w + A*l = B*r := Nat.sub_add_cancel lt.le
      unfold p t
      nlinarith [congrArg (A * ·) eq]
    have d : p ∣ A*w := (Nat.dvd_add_right (dvd_mul_right p l)).mp
      (by rw [add_comm,id]; exact dvd_mul_of_dvd_right h B)
    have le := Nat.le_of_dvd (show 0 < w from Nat.sub_pos_of_lt lt) (cop.dvd_of_dvd_mul_left d)
    have le2 := Nat.pow_le_pow_left le 2
    exact (show w^2 < p^2 by rw [one_mul] at bd; exact bd).not_ge le2
  have h : t^2 ∣ 4*g := (((prime.coprime_iff_not_dvd.mpr no).symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right dv
  by_cases z : l = 0
  · exact (pow_dvd_pow_of_dvd (show A ∣ t by simp [t,z]) 2).trans h
  have lo : 2 ≤ r := by
    have : A ≤ A*l := Nat.le_mul_of_pos_right A (by omega)
    by_contra! bad
    have : r = 1 := by omega
    rw [this,mul_one] at lt
    omega
  have tlo : 2*A+B ≤ t := by
    unfold t
    rw [mul_comm 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ lo) (Nat.le_mul_of_pos_right _ (by omega))
  have upper := (Nat.pow_le_pow_left tlo 2).trans (Nat.le_of_dvd (by positivity) h)
  exfalso
  nlinarith [Nat.mul_lt_mul_of_pos_right ba pb]

theorem index_divisors {A B g n : ℕ} (pg : 0 < g) (cop : A.Coprime B)
    (mem : n ∈ pairIndices (A^2*g) (B^2*g)) :
    n ∣ g ∧ A^2+B^2 ∣ g + g/n := by
  let p := A^2+B^2
  obtain ⟨hn,_,_,dv⟩ := (Finset.mem_filter.mp mem).2
  have dn := (Nat.mem_divisors.mp (Finset.mem_filter.mp mem).1).1
  rw [Nat.gcd_mul_right,((cop.pow_left 2).pow_right 2).gcd_eq_one,one_mul] at dn
  let e := g/n
  have en : n*e = g := Nat.mul_div_cancel' dn
  have rem : B^2*g / n = B^2*e := by
    conv_lhs => rw [← en,mul_left_comm]
    exact Nat.mul_div_cancel_left _ (by omega)
  rw [rem,← add_mul] at dv
  have d : p ∣ (A^2)^2*g + (B^2)^2*e := by
    apply Nat.dvd_of_mul_dvd_mul_right pg
    convert dv using 1
    ring
  have cp : p.Coprime A :=
    (Nat.coprime_add_iff_right (dvd_pow_self A (by decide : 2 ≠ 0))).mpr (cop.pow_right 2) |>.symm
  have sm : p ∣ g+e := by
    apply ((cp.pow_right 2).pow_right 2).dvd_of_dvd_mul_left
    have q := dvd_add d (dvd_mul_right p (A^2*e))
    rw [show (A^2)^2*g + (B^2)^2*e + p*(A^2*e) =
        p*(B^2*e) + (A^2)^2*(g+e) by unfold p; ring] at q
    exact (Nat.dvd_add_right (dvd_mul_right p _)).mp q
  exact ⟨dn,sm⟩

theorem small_prime_index {A B g n : ℕ} (pg : 0 < g)
    (cop : A.Coprime B) (prime : (A^2+B^2).Prime) (small : g < A^2+B^2)
    (mem : n ∈ pairIndices (A^2*g) (B^2*g)) : n = g := by
  let p := A^2+B^2
  let e := g/n
  obtain ⟨dn,sm⟩ := index_divisors pg cop mem
  have hn := (Finset.mem_filter.mp mem).2.1
  have pe : 0 < e := Nat.div_pos (Nat.le_of_dvd pg dn) (by omega)
  have en : n*e = g := Nat.mul_div_cancel' dn
  have le : e ≤ g := Nat.div_le_self _ _
  change p ∣ g+e at sm
  have eq : g+e = p := by
    obtain ⟨k,hk⟩ := sm
    have lt : g+e < 2*p := by unfold p; omega
    have one : k = 1 := by
      have nz : k ≠ 0 := by intro z; rw [z,mul_zero] at hk; omega
      by_contra! h
      have ge := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
      rw [mul_comm p 2] at ge
      omega
    rw [hk,one,mul_one]
  have ed : e ∣ p := eq ▸ dvd_add (show e ∣ g from ⟨n,by rw [mul_comm,en]⟩) (dvd_refl e)
  have unit := (Nat.dvd_prime prime).mp ed
  have one : e = 1 := unit.resolve_right (by omega)
  rwa [one,mul_one] at en

end CatLib.Frobenius.Tower.Perron
