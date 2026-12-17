/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:40:01 +08:00
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # Concentration of dimensions and codegrees above the pivotal cutoff

The constants here are the finite estimates of Dong–Palcoux–Plessis,
Lemma 4.5. All inequalities are proved over the reals. -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour

/-- The second twist moment bounds each of the three non-Perron reciprocal
codegrees strictly between one quarter and one half, and their product
strictly above one thirty-sixth. -/
theorem pivotal_reciprocal_concentration {t q₀ q₁ q₂ q₃ S : ℝ}
    (large : 60≤t) (recip : t^2*q₀=1)
    (mass : q₀+q₁+q₂+q₃=1) (sumD : S≤7*t/4)
    (moment : 9*t^2*(q₀^2+q₁^2+q₂^2+q₃^2)≤3*t^2+6+2*S) :
    (1/4<q₁ ∧ q₁<1/2) ∧ (1/4<q₂ ∧ q₂<1/2) ∧
      (1/4<q₃ ∧ q₃<1/2) ∧ 1/36<q₁*q₂*q₃ := by
  let m := (1-q₀)/3
  let V := (q₁-m)^2+(q₂-m)^2+(q₃-m)^2
  have tpos : 0<t := by linarith
  have Dpos : 0<t^2 := sq_pos_of_pos tpos
  have Dlarge : 3600≤t^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr large) (by linarith : 0≤t+60)]
  have qpos : 0<q₀ := pos_of_mul_pos_right (recip ▸ one_pos) Dpos.le
  have qsmall : q₀≤1/3600 := by nlinarith only [mul_le_mul_of_nonneg_right Dlarge qpos.le,recip]
  have expanded : q₀^2+q₁^2+q₂^2+q₃^2 = V+(1-2*q₀+4*q₀^2)/3 := by
    dsimp [V,m]
    linear_combination (2/3 : ℝ)*(1-q₀)*mass
  rw [expanded] at moment
  have hV : 9*t^2*V≤12+7*t/2 := by
    nlinarith only [moment,sumD,recip,sq_nonneg (t*q₀)]
  have upper : V≤37/5400 := by
    by_contra! bad
    have tbound : 12+7*t/2≤9*t^2*(37/5400) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr large) (show 0≤37*t+120 by linarith)]
    nlinarith only [hV,tbound,mul_pos Dpos (sub_pos.mpr bad)]
  have small {x : ℝ} (hx : (x-m)^2≤V) : 1/4<x ∧ x<1/2 := by
    have ax : |x-m|<83/1000 := (abs_lt_of_sq_lt_sq (by nlinarith only [hx,upper]) (by norm_num))
    dsimp [m] at ax
    obtain ⟨lo,hi⟩ := abs_lt.mp ax
    constructor <;> linarith
  have s₁ := small (x:=q₁) (by dsimp [V]; nlinarith only [sq_nonneg (q₂-m),sq_nonneg (q₃-m)])
  have s₂ := small (x:=q₂) (by dsimp [V]; nlinarith only [sq_nonneg (q₁-m),sq_nonneg (q₃-m)])
  have s₃ := small (x:=q₃) (by dsimp [V]; nlinarith only [sq_nonneg (q₁-m),sq_nonneg (q₂-m)])
  refine ⟨s₁,s₂,s₃,?_⟩
  have h₁ := sub_nonneg.mpr s₁.1.le
  have h₂ := sub_nonneg.mpr s₂.1.le
  have h₃ := sub_nonneg.mpr s₃.1.le
  nlinarith only [mass,qsmall,mul_nonneg (mul_nonneg h₁ h₂) h₃,
    mul_nonneg h₁ h₂,mul_nonneg h₁ h₃,mul_nonneg h₂ h₃]

/-- The lower bound on the diagonal multiplicity sum from the third twist
moment concentrates the dimension on the largest simple. -/
theorem pivotal_dimension_concentration {t x y z A : ℝ} (large : 60≤t)
    (xp : 0≤x) (yp : 0≤y) (zp : 0≤z) (xy : y≤x) (xz : z≤x)
    (total : 1+x^2+y^2+z^2=t^2)
    (lower : t^2-25-4*(x+y+z)≤A)
    (upper : A≤(x^4+y^4+z^4)/t^2+
        2*(x*(1-x^2/t^2)+y*(1-y^2/t^2)+z*(1-z^2/t^2))) :
    t^2-x^2<7*t/2 := by
  let E := t^2-x^2
  have tpos : 0<t := by linarith
  have tp : 0<t^2 := sq_pos_of_pos tpos
  have eq : E=1+y^2+z^2 := by dsimp [E]; linarith only [total]
  have Ep : 0≤E := eq ▸ by positivity
  have xt : x≤t := (sq_le_sq₀ xp tpos.le).mp (by linarith only [total,sq_nonneg y,sq_nonneg z])
  have sum_le : x+y+z≤2*t := (sq_le_sq₀ (by positivity) (by positivity)).mp (by
    nlinarith only [total,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z),sq_nonneg t])
  have squares : x^4+y^4+z^4 ≤ x^2*t^2 := by
    rw [←total]
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr ((sq_le_sq₀ yp xp).mpr xy)),
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr ((sq_le_sq₀ zp xp).mpr xz)),sq_nonneg x]
  have coarse : E≤13*t := by
    have ub := (div_le_iff₀ tp).mpr squares
    have one (a : ℝ) (ap : 0≤a) : a*(1-a^2/t^2)≤a := by
      nlinarith only [mul_nonneg ap (div_nonneg (sq_nonneg a) tp.le)]
    dsimp [E]
    linarith only [ub,one x xp,one y yp,one z zp,upper,lower,sum_le,large]
  let v := Real.sqrt (2*E)
  have vp : 0≤v := Real.sqrt_nonneg _
  have vsq : v^2=2*E := Real.sq_sqrt (by positivity)
  have yz : y+z≤v := (sq_le_sq₀ (add_nonneg yp zp) vp).mp (by
    nlinarith only [eq,vsq,sq_nonneg (y-z)])
  have sum4 : (x^4+y^4+z^4)/t^2 ≤ t^2-2*E+(2*E^2)/t^2 := by
    apply (div_le_iff₀ tp).mpr
    have id : x^2=t^2-E := by dsimp [E]; ring
    rw [show x^4=(x^2)^2 by ring,id]
    field_simp
    nlinarith only [show E^2=(1+y^2+z^2)^2 by rw [eq],mul_nonneg (sq_nonneg y) (sq_nonneg z),
      sq_nonneg y,sq_nonneg z]
  have largest : x*(1-x^2/t^2)≤E/t := by
    rw [show 1-x^2/t^2=E/t^2 by dsimp [E];field_simp]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ tp tpos).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr xt) (mul_nonneg Ep tpos.le)]
  have small_term (a : ℝ) (ap : 0≤a) : a*(1-a^2/t^2)≤a := by
    linarith only [mul_nonneg ap (div_nonneg (sq_nonneg a) tp.le)]
  have estimate : 2*E-2*E^2/t^2-2*E/t-6*v-4*t-25≤0 := by
    have hy := small_term y yp
    have hz := small_term z zp
    simp only [div_eq_mul_inv] at lower upper sum4 largest hy hz ⊢
    linarith only [lower,upper,sum4,largest,hy,hz,yz,xt]
  change E<7*t/2
  by_contra! high
  let v₀ := Real.sqrt (7*t)
  have v₀p : 0≤v₀ := Real.sqrt_nonneg _
  have v₀sq : v₀^2=7*t := Real.sq_sqrt (by positivity)
  have v₀le : v₀≤v := (sq_le_sq₀ v₀p vp).mp (by linarith only [v₀sq,vsq,high])
  have v₀20 : 20≤v₀ := (sq_le_sq₀ (by norm_num) v₀p).mp (by linarith only [v₀sq,large])
  have diff : 6*(v-v₀)≤(3/10)*(E-7*t/2) := by
    nlinarith only [vsq,v₀sq,mul_nonneg (sub_nonneg.mpr v₀le) (show 0≤v+v₀-40 by linarith)]
  have quad : (2*E^2/t^2)-(49/2)≤(33/t)*(E-7*t/2) := by
    apply (mul_le_mul_iff_left₀ tp).mp
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr coarse) (sub_nonneg.mpr high)]
  have lin : (35/t)*(E-7*t/2)≤(7/10)*(E-7*t/2) := by
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr high)
    exact (div_le_iff₀ tpos).mpr (by linarith)
  have base : 6*v₀<3*t-57 := by
    apply (sq_lt_sq₀ (by positivity) (by linarith)).mp
    nlinarith only [v₀sq,mul_nonneg (sub_nonneg.mpr large) (show 0≤t-6 by linarith)]
  have linear : 2*E/t-7=(2/t)*(E-7*t/2) := by field_simp
  simp only [div_eq_mul_inv] at estimate base diff quad linear lin high
  nlinarith only [estimate,base,diff,quad,linear,lin,high]

end CatLib.RankFour
