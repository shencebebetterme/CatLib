/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:28:32 +08:00
-/
module

public import CatLib.Classification.RankFour.SignedTwoBounds

/-! # Two rational complementary signed codegrees in the quadratic field

Above the global dimension cutoff the reciprocal mass forces both
integral codegrees to be three. The two possible size ranges of the
remaining dimension are ruled out by the norm-one unit equation and
the second-moment budget, respectively.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField

/-- For two integral complementary codegrees, the large-dimension
regime forces a repeated three and the trace-three norm-one quotient. -/
theorem rational_complement_parameters {D E e u : ℝ} {k g h : ℕ} {z : ℤ}
    (large : 1000≤D) (ep : 0<e) (order : e≤E) (kp : 0<k)
    (low : (k:ℝ)<u) (hi : u<e) (upper : u=k*D/E) (trace : u+k/u=z)
    (gl : 3≤g) (hl : 3≤h) (recip : 1/E+1/e=1-1/(g:ℝ)-1/(h:ℝ)) :
    g=3 ∧ h=3 ∧ k=1 ∧ z=3 ∧ 375<E ∧ e≤6 := by
  have Ep := ep.trans_le order
  have eq := (eq_div_iff Ep.ne').mp upper
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have weak (n : ℕ) (p : 3≤n) : 1/(n:ℝ)≤1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p)
  have mass : 1/3≤1/E+1/e := by linarith only [recip,weak g gl,weak h hl]
  have cap : e≤6 := by
    by_contra! high
    linarith only [mass,one_div_le_one_div_of_le ep order,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<6) high]
  have E160 : 160<E := by
    nlinarith only [large,eq,mul_pos (sub_pos.mpr (hi.trans_le cap)) Ep,
      mul_nonneg (sub_nonneg.mpr k1) (show 0≤D by linarith only [large])]
  have small : e<13/4 := by
    by_contra! big
    linarith only [mass,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13/4) big,
      one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<160) E160]
  obtain ⟨rfl,rfl⟩ := small_upper_quotient kp low (hi.trans small) trace
  have bigger := quadratic_larger_conjugate_gt kp low trace
  have upos : 0<u := by linarith only [bigger]
  have upperMass : 1/E+1/e<5/12 := by
    linarith only [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<160) E160,
      one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<13/5) (bigger.trans hi)]
  have strong (n : ℕ) (p : 3<n) : 1/(n:ℝ)≤1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4≤n by omega))
  have gg : g=3 := by
    by_contra! ne
    linarith only [upperMass,recip,weak h hl,strong g (show 3<g by omega)]
  have hh : h=3 := by
    by_contra! ne
    linarith only [upperMass,recip,weak g gl,strong h (show 3<h by omega)]
  have u8 : u<8/3 := by
    by_contra! no
    norm_num at trace
    field_simp at trace
    nlinarith only [trace,no,sq_nonneg (u-8/3)]
  norm_num at eq
  exact ⟨gg,hh,rfl,rfl,by nlinarith only [eq,large,mul_pos (sub_pos.mpr u8) Ep],cap⟩

private theorem unit_gap : ∀ n : Fin 268, 125≤n.val →
    ∀ b : Fin 600, b.val^2+20≠5*n.val^2 := by decide +kernel

/-- A norm-one integer with large trace cannot inhabit this interval
in the real quadratic field with discriminant five. -/
theorem quadratic_unit_gap {n b : ℤ} (lower : 125≤n) (upper : n≤267)
    (eq : b^2=5*(n^2-4)) : False := by
  let N : Fin 268 := ⟨n.toNat,by omega⟩
  have bound : b.natAbs<600 := by
    by_contra! big
    have sq : (b.natAbs:ℤ)^2=b^2 := by simp
    have ub : n^2≤267^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr upper) (show 0≤267+n by omega)]
    have lb : (600:ℤ)≤b.natAbs := by exact_mod_cast big
    nlinarith only [sq,eq,ub,sq_nonneg ((b.natAbs:ℤ)-600),lb]
  let B : Fin 600 := ⟨b.natAbs,bound⟩
  apply unit_gap N (by dsimp [N];omega) B
  have eq' : (B.val:ℤ)^2+20=5*(N.val:ℤ)^2 := by
    simp only [B,N,Int.natCast_natAbs,sq_abs,Int.toNat_of_nonneg (show 0≤n by omega)]
    linarith only [eq]
  exact_mod_cast eq'

/-- The inverse-square moments from the ordinary conjugate and the
three known signed entries exclude signed dimension at least 800. -/
theorem three_pair_moment_contradiction {E e u U V : ℝ} (big : 800≤E) (ep : 0<e)
    (recip : 1/E+1/e=1/3) (lower : 13/5<u) (ordinary : (u/e)^2≤U)
    (signed : (1/e)^2+2*(1/3)^2≤V) (budget : E*(U+V-1)≤1+Real.sqrt (3*(E-1))) : False := by
  have Ep : 0<E := by linarith only [big]
  have cap : e<151/50 := by
    by_contra! no
    linarith only [recip,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<800) big,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<151/50) no]
  have one : 33/100≤1/e := by linarith only [one_div_lt_one_div_of_lt ep cap]
  have ratio : 6/7≤u/e := (le_div_iff₀ ep).mpr (by linarith only [cap,lower])
  have mass : 13/200≤U+V-1 := by
    nlinarith only [ordinary,signed,mul_nonneg (sub_nonneg.mpr ratio) (by linarith only [ratio] : 0≤u/e+6/7),
      mul_nonneg (sub_nonneg.mpr one) (by linarith only [one] : 0≤1/e+33/100)]
  have small : Real.sqrt (3*(E-1))<13*E/200-1 := by
    apply (Real.sqrt_lt (by linarith only [big]) (by linarith only [big])).mpr
    nlinarith only [big,mul_nonneg (sub_nonneg.mpr big) Ep.le]
  linarith only [budget,small,mul_le_mul_of_nonneg_left mass Ep.le]

/-- Two integral complementary signed codegrees force the global
Frobenius–Perron dimension below 1,000. -/
theorem rational_complement_cutoff {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} (pair : ∀ x : K, ((Algebra.trace ℚ K x:ℚ):ℂ)=(x:ℂ)+τ x ∧
      ((Algebra.norm ℚ x:ℚ):ℂ)=(x:ℂ)*τ x) {D E e u U V : ℝ} {k g h : ℕ} {z : ℤ}
    (Emem : (E:ℂ)∈K) (Ec : τ (E:ℂ)=(e:ℂ)) (div : g=3 → IsIntegral ℤ ((E:ℂ)/3))
    (um : (u:ℂ)∈K) (ui : IsIntegral ℤ (u:ℂ)) (uc : τ (u:ℂ)=(k:ℂ)/(u:ℂ))
    (ep : 0<e) (order : e≤E) (kp : 0<k) (low : (k:ℝ)<u) (hi : u<e)
    (upper : u=k*D/E) (trace : u+k/u=z) (gl : 3≤g) (hl : 3≤h)
    (recip : 1/E+1/e=1-1/(g:ℝ)-1/(h:ℝ)) (ordinary : (u/e)^2≤U)
    (signed : (1/e)^2+(1/(g:ℝ))^2+(1/(h:ℝ))^2≤V)
    (budget : E*(U+V-1)≤1+Real.sqrt (3*(E-1))) : D<1000 := by
  by_contra! large
  obtain ⟨rfl,rfl,rfl,rfl,El,eu⟩ := rational_complement_parameters large ep order kp low hi upper trace gl hl recip
  have mass : 1/E+1/e=1/3 := recip.trans (by norm_num)
  have ul := quadratic_larger_conjugate_gt kp low trace
  by_cases big : 800≤E
  · exact three_pair_moment_contradiction big ep mass ul ordinary (by norm_num at signed ⊢;linarith only [signed]) budget
  have Ep := ep.trans_le order
  have unitProd : (E/3-1)*(e/3-1)=1 := by field_simp at mass;nlinarith only [mass]
  let a := (E:ℂ)/3-1
  have am : a∈K := K.sub_mem (K.div_mem Emem (K.natCast_mem 3)) K.one_mem
  have ai : IsIntegral ℤ a := (div rfl).sub isIntegral_one
  have ac : τ a=(e:ℂ)/3-1 := by simp only [a,map_sub,map_div₀,Ec,map_ofNat,map_one]
  have an : a*τ a=1 := by rw [ac];dsimp [a];exact_mod_cast unitProd
  obtain ⟨n,_,nt,_⟩ := RankThree.quadratic_trace_norm_integers K pair am ai
  have nr : (n:ℝ)=E/3+e/3-2 := by
    rw [ac] at nt
    change (n:ℂ)=(E:ℂ)/3-1+((e:ℂ)/3-1) at nt
    exact_mod_cast (show (n:ℂ)=(E:ℂ)/3+(e:ℂ)/3-2 by linear_combination nt)
  have e3 : 3<e := by
    by_contra! le
    linarith only [mass,one_div_pos.mpr Ep,one_div_le_one_div_of_le ep le]
  have nl : 125≤n := by
    have : (124:ℝ)<n := by linarith only [El,e3,nr]
    have : (124:ℤ)<n := by exact_mod_cast this
    omega
  have nh : n≤267 := by
    have : (n:ℝ)≤267 := by linarith only [eu,nr,lt_of_not_ge big]
    exact_mod_cast this
  let b := (2*a-n)*(2*(u:ℂ)-3)
  have bm : b∈K := K.mul_mem (K.sub_mem (K.mul_mem (K.natCast_mem 2) am) (K.intCast_mem n))
    (K.sub_mem (K.mul_mem (K.natCast_mem 2) um) (K.natCast_mem 3))
  have bi : IsIntegral ℤ b := (((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul ai).sub (isIntegral_intCast n)).mul
    (((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul ui).sub (isIntegral_natCast 3))
  have co : (u:ℂ)+1/(u:ℂ)=3 := by exact_mod_cast trace
  have uc' : τ (u:ℂ)=1/(u:ℂ) := by simpa using uc
  have fixed : τ b=b := by
    have x : 2*τ a-n= -(2*a-n) := by linear_combination -2*nt
    have y : 2*τ (u:ℂ)-3= -(2*(u:ℂ)-3) := by rw [uc'];linear_combination 2*co
    simp only [b,map_mul,map_sub,map_ofNat,map_intCast,x,y,neg_mul_neg]
  obtain ⟨t,_,bt,_⟩ := RankThree.quadratic_trace_norm_integers K pair bm bi
  rw [fixed] at bt
  have val : ((t/2:ℚ):ℂ)=b := by push_cast;linear_combination (1/2:ℂ)*bt
  have br : IsIntegral ℤ (t/2:ℚ) := (isIntegral_algebraMap_iff (B:=ℂ)).mp (show IsIntegral ℤ ((t/2:ℚ):ℂ) by rwa [val])
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp br
  have mb : (m:ℂ)=b := by rw [←val];exact_mod_cast hm
  have first : (2*a-n)^2=(n:ℂ)^2-4 := by linear_combination -4*a*nt-4*an
  have second : (2*(u:ℂ)-3)^2=5 := by
    field_simp [show (u:ℂ)≠0 by exact_mod_cast (show (0:ℝ)<u by linarith only [ul]).ne'] at co
    linear_combination 4*co
  apply quadratic_unit_gap nl nh (b:=m)
  exact_mod_cast (show (m:ℂ)^2=5*((n:ℂ)^2-4) by rw [mb,show b^2=_ from mul_pow ..,first,second,mul_comm])

end CatLib.RankFour
