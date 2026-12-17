/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:58:21 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedQuadraticCriterion
public import CatLib.Classification.RankFour.FixedQuadraticTen
public import CatLib.Classification.RankFour.FixedQuadraticSeven

/-! # The small complementary codegrees in Theorem 7.2

Only the signed table has a codegree-two character here. The ordinary
table enters through the quadratic dimension quotient.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField

/-- If the smaller conjugate of a totally positive quadratic integer is
below one, its larger conjugate exceeds 13/5. -/
theorem quadratic_larger_conjugate_gt {s : ℝ} {k : ℕ} {t : ℤ}
    (positive : 0<k) (larger : (k:ℝ)<s) (trace : s+k/s=t) : 13/5<s := by
  have unit : (1:ℝ)≤k := by exact_mod_cast positive
  have sp : 0<s := by linarith
  have eq : s^2+k=(t:ℝ)*s := by field_simp at trace; nlinarith only [trace]
  have strict : (k:ℝ)+1<t := by
    by_contra! no
    nlinarith only [eq,mul_pos (sub_pos.mpr (unit.trans_lt larger)) (sub_pos.mpr larger),
      mul_le_mul_of_nonneg_right no sp.le]
  have lower : (k:ℝ)+2≤t := by
    have : (k:ℤ)+1<t := by exact_mod_cast strict
    exact_mod_cast (show (k:ℤ)+2≤t by omega)
  by_contra! bound
  nlinarith only [eq,mul_nonneg (sub_nonneg.mpr lower) sp.le,
    mul_nonneg (sub_nonneg.mpr unit) (sub_nonneg.mpr (unit.trans_lt larger).le),
    mul_nonneg (sub_nonneg.mpr (unit.trans_lt larger).le) (sub_nonneg.mpr bound),bound]

/-- Given the quadratic ENO quotient and the central divisibility of the
complementary codegree, only five sums of two squares survive. -/
theorem short_signed_complement {E e u : ℝ} {k : ℕ} {z r t h : ℤ}
    (positive : 0<e) (order : e≤E) (kp : 0<k) (ul : (k:ℝ)<u) (uh : u<e)
    (trace : u+k/u=z) (norm : (h:ℝ)^2≤E*e) (min : 3≤h) (form : h=2+r^2+t^2)
    (recip : 1/E+1/e=1/2-1/(h:ℝ)) : h=3 ∨ h=4 ∨ h=6 ∨ h=7 ∨ h=10 := by
  have ep := positive.trans_le order
  have small := (quadratic_larger_conjugate_gt kp ul trace).trans uh
  have cap : h≤10 := by
    by_contra! high
    have high' : (11:ℝ)≤h := by exact_mod_cast (show 11≤h by omega)
    have large : 121≤E*e := by
      nlinarith only [norm,high',mul_nonneg (sub_nonneg.mpr high') (by linarith only [high'] : 0≤(h:ℝ)+11)]
    have mass : (9/22:ℝ)≤1/E+1/e := by
      have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11) high'
      linarith only [this,recip]
    have identity : (1/E+1/e)*(E*e)=E+e := by field_simp; ring
    have bound := mul_le_mul_of_nonneg_right mass (mul_pos ep positive).le
    rw [identity] at bound
    nlinarith only [large,bound,mul_nonneg (sub_nonneg.mpr (small.trans_le order).le) (sub_nonneg.mpr small.le)]
  have rr : -2≤r ∧ r≤2 := by
    constructor <;> by_contra! no
    · nlinarith only [cap,form,sq_nonneg t,sq_nonneg (r+3),show r≤ -3 by omega]
    · nlinarith only [cap,form,sq_nonneg t,sq_nonneg (r-3),show 3≤r by omega]
  have tt : -2≤t ∧ t≤2 := by
    constructor <;> by_contra! no
    · nlinarith only [cap,form,sq_nonneg r,sq_nonneg (t+3),show t≤ -3 by omega]
    · nlinarith only [cap,form,sq_nonneg r,sq_nonneg (t-3),show 3≤t by omega]
  obtain ⟨rl,rh⟩ := rr
  obtain ⟨tl,th⟩ := tt
  interval_cases r <;> interval_cases t <;> norm_num at form <;> omega

/-- For a quadratic pair of signed rows, the central quotient also
excludes codegrees four, seven and ten. No fixed-quotient assumption on the ordinary
fusion table is required. -/
theorem FixedQuadraticRow.short_complement {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} {Q : FixedQuotient} {E e u : ℝ} (row : FixedQuadraticRow Q K τ E e)
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    (positive : 0<e) (order : e≤E) {k : ℕ} (kp : 0<k) (ul : (k:ℝ)<u) (uh : u<e)
    {z : ℤ} (trace : u+k/u=z) (um : (u:ℂ)∈K) (ui : IsIntegral ℤ (u:ℂ))
    (uc : τ (u:ℂ)=(k:ℂ)/(u:ℂ)) {D : ℝ} (upper : u=k*D/E)
    (div : ∀ r t : ℤ,Q.Character (r:ℂ) (t:ℂ) → IsIntegral ℤ ((E:ℂ)/((2+r^2+t^2:ℤ):ℂ))) :
    ∃ r t : ℤ,Q.Character (r:ℂ) (t:ℂ) ∧ (2+r^2+t^2=3 ∨ (2+r^2+t^2=6 ∧ D<234)) ∧
      1/E+1/e=1/2-1/((2+r^2+t^2:ℤ):ℝ) := by
  obtain ⟨r,t,χ,min,recip⟩ := row.partner pair (positive.trans_le order)
  let h : ℤ := 2+r^2+t^2
  have hp : (0:ℝ)<h := by exact_mod_cast (show (0:ℤ)<h by exact lt_of_lt_of_le (by decide : (0:ℤ)<3) min)
  have mem : (E:ℂ)∈K := row.mass ▸ K.add_mem (K.add_mem (K.natCast_mem 2) (K.pow_mem row.x_mem 2)) (K.pow_mem row.y_mem 2)
  have other : τ (E:ℂ)=(e:ℂ) := by rw [←row.mass];simpa [map_ofNat] using row.conjugate
  obtain ⟨m,n,tr,norm⟩ := RankThree.quadratic_trace_norm_integers K pair (K.div_mem mem (K.intCast_mem h)) (div r t χ)
  rw [map_div₀,other,map_intCast] at tr norm
  have prod : (n:ℝ)=(E/h)*(e/h) := by exact_mod_cast norm
  have one : 1≤n := by
    have p : (0:ℝ)<n := prod ▸ mul_pos (div_pos (positive.trans_le order) hp) (div_pos positive hp)
    exact_mod_cast (show (0:ℤ)<n by exact_mod_cast p)
  field_simp [hp.ne'] at prod
  have nr : E*e=(h:ℝ)^2*n := by linear_combination -prod
  have lower : (h:ℝ)^2≤E*e := nr ▸ le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast one)
  have opts := short_signed_complement positive order kp ul uh trace lower min rfl recip
  have left : row.x≠r ∨ row.y≠t := by
    by_contra! eq
    have moved := row.moved
    simp [eq.1,eq.2] at moved
  have right : τ row.x≠r ∨ τ row.y≠t := by
    by_contra! eq
    exact left.elim (fun bad => bad (τ.injective (eq.1.trans (map_intCast τ r).symm)))
      (fun bad => bad (τ.injective (eq.2.trans (map_intCast τ t).symm)))
  have four : h≠4 := by
    intro h4
    apply FixedQuotient.codegree_four_impossible row.character (row.character.map τ) χ row.moved left right h4 (n:=n)
    rw [row.mass,row.conjugate]
    rw [h4] at nr
    exact_mod_cast (by norm_num at nr;exact nr : E*e=16*n)
  have ten : h≠10 := by
    intro h10
    apply FixedQuotient.codegree_ten_impossible row.character (row.character.map τ) χ row.moved left right h10 (n:=n)
    rw [row.mass,row.conjugate]
    rw [h10] at nr
    exact_mod_cast (by norm_num at nr;exact nr : E*e=100*n)
  have exclude (bad : h=6 ∨ h=7) (kk : k=1) (zz : z=3) : False := by
    subst k z
    have p : (0:ℝ)<u := by norm_num at ul;linarith
    have co : (u:ℂ)+1/(u:ℂ)=3 := by exact_mod_cast trace
    have aux : (u:ℂ)^2+1=3*u := by field_simp [show (u:ℂ)≠0 by exact_mod_cast p.ne'] at co;linear_combination co
    let g := 2*(u:ℂ)-3
    apply row.codegree_six_seven_impossible pair χ (h:=h) rfl bad left right (g:=g)
    · exact K.sub_mem (K.mul_mem (K.natCast_mem 2) um) (K.natCast_mem 3)
    · exact ((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul ui).sub (isIntegral_natCast 3)
    · simp only [g,map_sub,map_mul,map_ofNat,uc,Nat.cast_one];linear_combination 2*co
    · dsimp [g];linear_combination 4*aux
  have seven : h≠7 := by
    intro h7
    have sum : (m:ℝ)=E/h+e/h := by exact_mod_cast tr
    change 1/E+1/e=1/2-1/(h:ℝ) at recip
    rw [h7] at sum recip nr
    norm_num at sum nr
    obtain ⟨kk,zz⟩ := seven_upper_quotient positive order kp ul uh trace nr
      (show E+e=7*m by linarith only [sum]) (recip.trans (by norm_num))
    exact exclude (Or.inr h7) kk zz
  have six (h6 : h=6) : D<234 := by
    change 1/E+1/e=1/2-1/(h:ℝ) at recip
    rw [h6] at recip
    have mass : 1/E+1/e=1/3 := recip.trans (by norm_num)
    have high : 13/4≤e := by
      by_contra! small
      obtain ⟨kk,zz⟩ := small_upper_quotient kp ul (uh.trans small) trace
      exact exclude (Or.inl h6) kk zz
    have e6 : e≤6 := by
      have q := one_div_le_one_div_of_le positive order
      by_contra! big
      have low := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<6) big
      linarith only [q,mass,low]
    have E39 : E≤39 := by
      have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13/4) high
      by_contra! big
      have low := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<39) big
      linarith only [mass,inv,low]
    have Eq : u*E=k*D := (eq_div_iff (positive.trans_le order).ne').mp upper
    have Epos := positive.trans_le order
    have bound : u*E<234 := lt_of_lt_of_le (mul_lt_mul_of_pos_right (uh.trans_le e6) Epos)
      (by linarith only [E39])
    by_contra! big
    have k1 : (1:ℝ)≤k := by exact_mod_cast kp
    nlinarith only [bound,Eq,big,mul_nonneg (sub_nonneg.mpr k1) (show 0≤D by linarith only [big])]
  exact ⟨r,t,χ,by change h=3 ∨ h=6 ∧ D<234;tauto,recip⟩

end CatLib.RankFour
