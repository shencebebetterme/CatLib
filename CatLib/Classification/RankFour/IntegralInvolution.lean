/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:40:39 +08:00
-/
module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

/-! # Integral dimensions in a fixed-involution rank-four table -/

@[expose] public section
namespace CatLib.RankFour

private theorem fixed_integral_edge {x y a c d : ℕ} (hx : 2≤x) (hy : 2≤y)
    (first : x^2=2+a*x) (mixed : x*y=c*y) (last : y^2=2+c*x+d*y)
    (even : 2∣2+x^2+y^2) : x=2 ∧ y=6 ∧ a=1 ∧ c=2 ∧ d=5 := by
  have xx : x∣2 := (Nat.dvd_add_iff_left (dvd_mul_left x a)).mpr
    (first ▸ dvd_pow_self x (by decide : 2≠0))
  have x2 := Nat.le_of_dvd (by decide : 0<2) xx
  obtain rfl : x=2 := by omega
  obtain rfl : c=2 := (Nat.eq_of_mul_eq_mul_right (by omega : 0<y) mixed).symm
  have last' : y^2=6+d*y := by simpa using last
  have yy : y∣6 := (Nat.dvd_add_iff_left (dvd_mul_left y d)).mpr
    (last' ▸ dvd_pow_self y (by decide : 2≠0))
  have y6 := Nat.le_of_dvd (by decide : 0<6) yy
  interval_cases y <;> norm_num at * <;> omega

private theorem fixed_integral_interior {x y a b c d : ℕ} (hx : 2≤x) (hy : 2≤y)
    (hb : 0<b) (hc : 0<c) (first : x^2=2+a*x+b*y)
    (mixed : x*y=b*x+c*y) (last : y^2=2+c*x+d*y) :
    x=2 ∧ y=2 ∧ a=0 ∧ b=1 ∧ c=1 ∧ d=0 := by
  let r := x.gcd y
  let u := x/r
  let v := y/r
  have rx : r ∣ x := Nat.gcd_dvd_left ..
  have ry : r ∣ y := Nat.gcd_dvd_right ..
  have rp : 0<r := Nat.gcd_pos_of_pos_left _ (by omega)
  have xu : r*u=x := Nat.mul_div_cancel' rx
  have yv : r*v=y := Nat.mul_div_cancel' ry
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd rp
  have up : 0<u := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at xu;omega
  have vp : 0<v := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at yv;omega
  have r2 : r ∣ 2 := (Nat.dvd_add_iff_left
    (dvd_add (dvd_mul_of_dvd_right rx a) (dvd_mul_of_dvd_right ry b))).mpr (by
      rw [←add_assoc,←first,pow_two]
      exact dvd_mul_of_dvd_left rx _)
  have tiny := Nat.le_of_dvd (by decide : 0<2) r2
  have mixed' : (r*u)*v=b*u+c*v := by
    apply Nat.eq_of_mul_eq_mul_left rp
    calc
      _ = x*y := by rw [←xu,←yv];ring
      _ = _ := by rw [mixed,←xu,←yv];ring
  have uv : u∣c*v := (Nat.dvd_add_iff_right (dvd_mul_left u b)).mpr
    (mixed' ▸ dvd_mul_of_dvd_left (dvd_mul_left u r) _)
  have vu : v∣b*u := (Nat.dvd_add_iff_left (dvd_mul_left v c)).mpr
    (mixed' ▸ dvd_mul_left v _)
  obtain ⟨B,hB⟩ := cop.symm.dvd_of_dvd_mul_right vu
  obtain ⟨C,hC⟩ := cop.dvd_of_dvd_mul_right uv
  have total : r=B+C := by
    apply Nat.eq_of_mul_eq_mul_right (mul_pos up vp)
    calc
      _ = (r*u)*v := by ring
      _ = _ := by rw [mixed',hB,hC];ring
  have Bp : 0<B := by by_contra! zero; have := Nat.eq_zero_of_le_zero zero; simp_all
  have Cp : 0<C := by by_contra! zero; have := Nat.eq_zero_of_le_zero zero; simp_all
  obtain h2 : r=2 := by omega
  obtain rfl : B=1 := by omega
  obtain rfl : C=1 := by omega
  simp only [mul_one] at hB hC
  have x2 : x=2*c := by rw [←xu,h2,hC]
  have y2 : y=2*b := by rw [←yv,h2,hB]
  rw [x2,y2] at first last
  let k := 1+b^2+c^2
  have cb : c∣k := by
    have h : k+a*c=3*c*c := by dsimp [k];nlinarith only [first]
    exact (Nat.dvd_add_iff_left (dvd_mul_left c a)).mpr (h ▸ dvd_mul_left c _)
  have bc : b∣k := by
    have h : k+d*b=3*b*b := by dsimp [k];nlinarith only [last]
    exact (Nat.dvd_add_iff_left (dvd_mul_left b d)).mpr (h ▸ dvd_mul_left b _)
  obtain ⟨l,hl⟩ := (hC ▸ hB ▸ cop.symm : b.Coprime c).mul_dvd_of_dvd_of_dvd bc cb
  have gt : 2*b*c<k := by
    dsimp [k]
    rcases le_total b c with h | h
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
      rw [hu];nlinarith
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
      rw [hu];nlinarith
  have three : 3≤l := by
    by_contra! small
    have := Nat.mul_le_mul_left (b*c) (show l≤2 by omega)
    rw [hl] at gt
    nlinarith only [gt,this]
  have lb : 3*b*c≤k := by
    rw [hl]
    nlinarith only [Nat.mul_le_mul_left (b*c) three]
  dsimp [k] at lb
  have one : b=c := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · nlinarith only [last,lb,Nat.mul_pos hb (Nat.sub_pos_of_lt lt),
        Nat.mul_sub b c b,Nat.sub_add_cancel (Nat.mul_le_mul_left b lt.le)]
    · nlinarith only [first,lb,Nat.mul_pos hc (Nat.sub_pos_of_lt gt),
        Nat.mul_sub c b c,Nat.sub_add_cancel (Nat.mul_le_mul_left c gt.le)]
  have cop' : b.Coprime c := by simpa only [hB,hC] using cop.symm
  rw [one] at cop'
  have c1 : c=1 := by simpa [Nat.coprime_iff_gcd_eq_one] using cop'
  have b1 : b=1 := one.trans c1
  simp only [b1,c1] at first last x2 y2 ⊢
  norm_num at *
  omega

/-- A fixed invertible and two noninvertible simples of integral dimensions
give the `(2,2)` dihedral table or the `(2,6)` candidate, up to swapping the
last two labels. The evenness input is divisibility at the formal codegree two. -/
theorem fixed_integral_dimensions {x y a b c d : ℕ} (hx : 2≤x) (hy : 2≤y)
    (first : x^2=2+a*x+b*y) (mixed : x*y=b*x+c*y) (last : y^2=2+c*x+d*y)
    (even : 2∣2+x^2+y^2) :
    (x=2 ∧ y=2 ∧ a=0 ∧ b=1 ∧ c=1 ∧ d=0) ∨
    (x=2 ∧ y=6 ∧ a=1 ∧ b=0 ∧ c=2 ∧ d=5) ∨
    (x=6 ∧ y=2 ∧ a=5 ∧ b=2 ∧ c=0 ∧ d=1) := by
  by_cases b0 : b=0
  · subst b
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := fixed_integral_edge hx hy (by simpa using first)
      (by simpa using mixed) last even
    simp
  by_cases c0 : c=0
  · subst c
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := fixed_integral_edge (a:=d) (c:=b) (d:=a) hy hx (by simpa using last)
      (by simpa [mul_comm] using mixed) (by nlinarith only [first]) (by simpa [add_assoc,add_comm,add_left_comm] using even)
    simp
  exact Or.inl (fixed_integral_interior hx hy (Nat.pos_of_ne_zero b0) (Nat.pos_of_ne_zero c0) first mixed last)

end CatLib.RankFour
