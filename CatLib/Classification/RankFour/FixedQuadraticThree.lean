/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:54:30 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedQuadraticBounds
public import CatLib.Classification.RankFour.FixedQuadraticFour
public import Mathlib.Data.Rat.Lemmas

/-! # Bounding the signed codegree-three case with an ordinary fixed invertible -/

@[expose] public section
namespace CatLib.RankFour

private theorem discriminant_square {E e s v : ℝ} {a k t H : ℤ} (an : a ≠ 0)
    (hH : 0 < H) (ep : 0 < e) (Ep : 0 < E) (sum : E+e=(a:ℝ)^2+24)
    (norm : E*e=6*((a:ℝ)^2+24)) (st : s+v=t) (sv : s*v=k)
    (mass : v/E+s/e=1/2-1/(H:ℝ)) : IsSquare ((t^2-4*k)*(a^2+24)) := by
  let z : ℚ := ((12*((1:ℚ)/2-1/H)-t)*((a:ℚ)^2+24))/a
  have ar : (a:ℝ) ≠ 0 := by exact_mod_cast an
  have Hr : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have pair : 2*(1/2-1/(H:ℝ))*(E*e) - (t:ℝ)*(E+e) = (s-v)*(E-e) := by
    rw [← mass,← st]; field_simp; ring
  rw [norm,sum] at pair
  have gap : (E-e)^2 = (a:ℝ)^2*((a:ℝ)^2+24) := by
    calc
      _ = (E+e)^2-4*(E*e) := by ring
      _ = _ := by rw [norm,sum];ring
  have discr : (s-v)^2=(t:ℝ)^2-4*k := by rw [←st,←sv]; ring
  have ez : (z:ℝ)*a = (s-v)*(E-e) := by
    rw [←pair]
    dsimp [z]; push_cast; field_simp; ring
  have z2 : (z:ℝ)^2 = ((t:ℝ)^2-4*k)*((a:ℝ)^2+24) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ar)
    rw [←mul_pow,ez,mul_pow,discr,gap]; ring
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨z,?_⟩
  exact_mod_cast (by push_cast; rw [←pow_two]; exact z2.symm :
    (((t^2-4*k)*(a^2+24):ℤ):ℝ)=(z:ℝ)*(z:ℝ))

/-- At signed codegree three, an unbounded dimension would force the ratio
to have discriminant five or eight. The signed square equation has discriminant
`a²+24`, and the two square classes are incompatible modulo nine. -/
theorem fixed_three_bound {D d E e : ℝ} {k : ℕ} {t H a : ℤ}
    (dp : 0<d) (ep : 0<e) (order : e ≤ E) (strict : E<D) (kp : 0 < k)
    (norm : E*e=k*(D*d)) (tr : E/D+e/d=t) (Hpos : 0<H)
    (ordinary : 1/D+1/d=1/2-1/(H:ℝ))
    (sumE : E+e=(a:ℝ)^2+24) (normE : E*e=6*((a:ℝ)^2+24)) (three : 3 ∣ a) : D < 1000 := by
  have Ep := ep.trans_le order
  have Dp := Ep.trans strict
  have Hp : (0:ℝ)<H := by exact_mod_cast Hpos
  let s := e/d
  let v := E/D
  have sp : 0<s := div_pos ep dp
  have vp : 0<v := div_pos Ep Dp
  have vk : v<1 := (div_lt_one Dp).mpr strict
  have sv : s*v=k := by dsimp [s,v];field_simp; nlinarith only [norm]
  have st : s+v=t := by dsimp [s,v];linarith only [tr]
  have sk : (k:ℝ)<s := by rw [←sv]; nlinarith only [mul_pos sp (sub_pos.mpr vk)]
  have ratio : s+k/s=t := by
    have q : (k:ℝ)/s=v := (div_eq_iff sp.ne').mpr (by rw [←sv,mul_comm])
    rw [q,st]
  have slo := norm_conjugate_gt_five_halves kp sk ratio
  have d2 : 2<d := by
    by_contra! le
    have := one_div_le_one_div_of_le dp le
    linarith only [this,ordinary,one_div_pos.mpr Dp,one_div_pos.mpr Hp]
  have twice : 2*s<e := by
    have h : s*d=e := div_mul_cancel₀ e dp.ne'
    nlinarith only [h,mul_pos sp (sub_pos.mpr d2)]
  have e12 : e ≤ 12 := by
    have xy : (E-6)*(e-6)=36 := by linear_combination normE-6*sumE
    by_contra! high
    nlinarith only [xy,mul_pos (sub_pos.mpr high) (by linarith : 0<E-6),
      order,high]
  have Ds : D*(k:ℝ)=s*E := by
    change (e/d)*(E/D)=(k:ℝ) at sv
    dsimp [s]; field_simp at sv ⊢; nlinarith only [sv]
  by_contra! big
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have large : 100 < E := by
    by_contra! le
    nlinarith only [Ds,big,mul_nonneg Dp.le (sub_nonneg.mpr k1),
      mul_le_mul_of_nonneg_right (by linarith only [e12,twice] : s≤6) Ep.le,le]
  have e7 : e < 7 := by
    by_contra! le
    have eq : (E-6)*(e-6)=36 := by linear_combination normE-6*sumE
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr le) (by linarith only [large] : 0≤E-6),large]
  have s7 : s<7/2 := by linarith
  have zk : (k:ℤ)+2≤t := by
    have ge : (k:ℝ)+1<t := by
      by_contra! ge
      nlinarith only [sv,st,mul_pos (by linarith only [slo] : 0<s-1) (sub_pos.mpr vk),ge]
    have : (k:ℤ)+1<t := by exact_mod_cast ge
    omega
  have kt : k=1 ∧ t=3 ∨ k=2 ∧ t=4 := by
    have k3 : k<4 := by exact_mod_cast (show (k:ℝ)<4 by linarith only [sk,s7])
    have t5 : t<5 := by exact_mod_cast (show (t:ℝ)<5 by linarith only [s7,st,vk])
    have t4 (one : k=1) : t<4 := by
      have vv : v<1/2 := by
        by_contra! le
        nlinarith only [mul_le_mul_of_nonneg_left le sp.le,slo,sv,show (k:ℝ)=1 by simp [one]]
      exact_mod_cast (show (t:ℝ)<4 by linarith only [s7,st,vv])
    omega
  have an : a ≠ 0 := by intro zz; rw [zz] at sumE; norm_num at sumE; linarith
  have mass : v/E+s/e=1/2-1/(H:ℝ) := by
    rw [←ordinary];dsimp [v,s];field_simp
  obtain ⟨z,eq⟩ := discriminant_square an Hpos ep Ep sumE normE st sv mass
  obtain ⟨j,rfl⟩ := three
  have mod9 : (z*z)%9=3 := by
    rcases kt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have ev : z*z=3+9*(5*j^2+13) := by norm_num at eq;linear_combination -eq
      omega
    · have ev : z*z=3+9*(8*j^2+21) := by norm_num at eq;linear_combination -eq
      omega
  rw [Int.mul_emod] at mod9
  have lo := Int.emod_nonneg z (by decide : (9:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by decide : (0:ℤ)<9)
  generalize z%9=i at *
  interval_cases i <;> norm_num at mod9

end CatLib.RankFour
