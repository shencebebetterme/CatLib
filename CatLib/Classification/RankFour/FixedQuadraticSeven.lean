/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:07:27 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedQuadraticCriterion

/-! # The norm obstruction at signed complementary codegree seven

The vector perpendicular to the two nonunit coordinates of the rational
character has norm minus twice its codegree. A trace-three norm-one dimension quotient
would put a square root of five in the same quadratic field. The two
anti-invariant elements then contradict congruences modulo 9 or 49.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField

private theorem short_norm_obstruction (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ}
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {v g : ℂ} (vm : v∈K) (gm : g∈K) (vi : IsIntegral ℤ v) (gi : IsIntegral ℤ g)
    {h : ℤ} (badNorm : h=6 ∨ h=7) (norm : v*τ v= -2*h) (anti : τ g= -g) (sq : g^2=5) : False := by
  obtain ⟨t,_,tr,_⟩ := RankThree.quadratic_trace_norm_integers K pair vm vi
  let b := (2*v-t)*g
  have bm : b∈K := K.mul_mem (K.sub_mem (K.mul_mem (K.natCast_mem 2) vm) (K.intCast_mem t)) gm
  have bi : IsIntegral ℤ b := (((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul vi).sub (isIntegral_intCast t)).mul gi
  have fixed : τ b=b := by
    simp only [b,map_mul,map_sub,map_ofNat,map_intCast,anti]
    linear_combination 2*g*tr
  obtain ⟨s,_,st,_⟩ := RankThree.quadratic_trace_norm_integers K pair bm bi
  rw [fixed] at st
  have val : ((s/2:ℚ):ℂ)=b := by push_cast;linear_combination (1/2:ℂ)*st
  have br : IsIntegral ℤ (s/2:ℚ) := (isIntegral_algebraMap_iff (B:=ℂ)).mp (show IsIntegral ℤ ((s/2:ℚ):ℂ) by rwa [val])
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp br
  have mb : (m:ℂ)=b := by rw [←val];exact_mod_cast hm
  have bs : (m:ℂ)^2=5*(t:ℂ)^2+40*h := by
    rw [mb,show b^2=(2*v-t)^2*g^2 from mul_pow ..,sq]
    linear_combination -20*v*tr-20*norm
  have z : m^2=5*t^2+40*h := by exact_mod_cast bs
  rcases badNorm with rfl|rfl
  · have bad : (m:ZMod 9)^2=5*(t:ZMod 9)^2+40*6 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) z
    have imposs : ∀ a b : ZMod 9,a^2≠5*b^2+40*6 := by decide +kernel
    exact imposs _ _ bad
  · have bad : (m:ZMod 49)^2=5*(t:ZMod 49)^2+40*7 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 49)) z
    have imposs : ∀ a b : ZMod 49,a^2≠5*b^2+40*7 := by decide +kernel
    exact imposs _ _ bad

/-- A totally positive quadratic integer strictly between its norm and
13/4 has norm one and trace three. -/
theorem small_upper_quotient {u : ℝ} {k : ℕ} {z : ℤ} (kp : 0<k) (lo : (k:ℝ)<u)
    (up : u<13/4) (tr : u+k/u=z) : k=1 ∧ z=3 := by
  have k₁ : (1:ℝ)≤k := by exact_mod_cast kp
  have upos := (zero_lt_one.trans_le k₁).trans lo
  have poly : u^2+k=(z:ℝ)*u := by field_simp at tr;nlinarith only [tr]
  have min : (k:ℤ)+2≤z := by
    have gt : (k:ℝ)+1<z := by
      by_contra! no
      nlinarith only [poly,mul_pos (sub_pos.mpr (k₁.trans_lt lo)) (sub_pos.mpr lo),mul_le_mul_of_nonneg_right no upos.le]
    have : (k:ℤ)+1<z := by exact_mod_cast gt
    omega
  have kz : k=1 := by
    by_contra! ne
    have lower : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
    have m : (k:ℝ)+2≤z := by exact_mod_cast min
    nlinarith only [poly,mul_nonneg (sub_nonneg.mpr m) upos.le,
      mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr (k₁.trans_lt lo).le),
      mul_nonneg (sub_nonneg.mpr (lower.trans_lt lo).le) (sub_nonneg.mpr up.le),up]
  refine ⟨kz,?_⟩
  subst k
  norm_num at min poly lo
  by_contra! ne
  have ge : (4:ℝ)≤z := by exact_mod_cast (show (4:ℤ)≤z by omega)
  nlinarith only [poly,mul_nonneg (sub_nonneg.mpr ge) upos.le,
    mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr up.le),up]

/-- The trace and norm restrictions at h=7 force the upper quotient to
be the large root of X²−3X+1. -/
theorem seven_upper_quotient {E e u : ℝ} {k : ℕ} {z m n : ℤ}
    (ep : 0<e) (ord : e≤E) (kp : 0<k) (lo : (k:ℝ)<u) (hi : u<e)
    (tr : u+k/u=z) (norm : E*e=49*n) (sum : E+e=7*m)
    (rec : 1/E+1/e=1/2-1/7) : k=1 ∧ z=3 := by
  have Ep := ep.trans_le ord
  have N : 0<n := by
    have : (0:ℝ)<n := by linarith only [norm,mul_pos Ep ep]
    exact_mod_cast this
  have rat : 14*(E+e)=5*(E*e) := by field_simp at rec;linarith only [rec]
  have par : 2*m=5*n := by
    exact_mod_cast (show 2*(m:ℝ)=5*n by linarith only [rat,norm,sum])
  have lowerN : (98:ℝ)≤E*e := by
    have : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
    linarith only [norm,this]
  have small : e<13/4 := by
    by_contra! ge
    nlinarith only [lowerN,rat,mul_nonneg (sub_nonneg.mpr (ge.trans ord)) (sub_nonneg.mpr ge)]
  have up : u<13/4 := hi.trans small
  exact small_upper_quotient kp lo up tr

/-- A quadratic row of a fixed-quotient table cannot have complementary
codegree six or seven in a field with an anti-invariant square root of five. -/
theorem FixedQuadraticRow.codegree_six_seven_impossible {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} {Q : FixedQuotient} {E e : ℝ} (row : FixedQuadraticRow Q K τ E e)
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {r t : ℤ} (χ : Q.Character (r:ℂ) (t:ℂ)) {h : ℤ} (size : 2+r^2+t^2=h) (bad : h=6 ∨ h=7)
    (left : row.x≠r ∨ row.y≠t) (right : τ row.x≠r ∨ τ row.y≠t)
    {g : ℂ} (gm : g∈K) (gi : IsIntegral ℤ g) (anti : τ g= -g) (sq : g^2=5) : False := by
  let v := (t:ℂ)*row.x-r*row.y
  have vm : v∈K := K.sub_mem (K.mul_mem (K.intCast_mem t) row.x_mem) (K.mul_mem (K.intCast_mem r) row.y_mem)
  have vi : IsIntegral ℤ v := ((isIntegral_intCast t).mul (FixedQuotient.x_integral row.character)).sub
    ((isIntegral_intCast r).mul (FixedQuotient.x_integral (row.character.swap Q)))
  have H := row.character.orthogonal Q χ left
  have J := (row.character.map τ).orthogonal Q χ right
  have R := row.character.orthogonal Q (row.character.map τ) row.moved
  have sz : 2+(r:ℂ)^2+t^2=h := by exact_mod_cast size
  apply short_norm_obstruction K pair vm gm vi gi bad _ anti sq
  dsimp only [v]
  simp only [map_sub,map_mul,map_intCast]
  linear_combination ((r:ℂ)^2+t^2)*R-(row.x*r+row.y*t)*J+2*H-2*sz

end CatLib.RankFour
