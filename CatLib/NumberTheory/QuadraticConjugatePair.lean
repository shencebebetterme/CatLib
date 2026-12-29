/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticIntegerCoordinates

/-! # Ordered pairs of totally positive quadratic integers

The integral trace, norm and quadratic coefficient give concrete
ordered roots and their reciprocal masses. A d-number supplies in
addition an integral trace for the ratio of conjugates.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open IntermediateField

/-- Coordinates for a conjugate pair with nonnegative half-difference.
The trace is a and the difference between the conjugates is b√c. -/
noncomputable def upperRoot (c a b : ℕ) : ℝ := ((a:ℝ)+b*Real.sqrt c)/2
noncomputable def lowerRoot (c a b : ℕ) : ℝ := ((a:ℝ)-b*Real.sqrt c)/2

private theorem root_product {c a b n : ℕ} (disc : a^2=4*n+c*b^2) :
    upperRoot c a b * lowerRoot c a b=n := by
  have h : (a:ℝ)^2=4*n+c*b^2 := by exact_mod_cast disc
  unfold upperRoot lowerRoot
  nlinarith only [h,congrArg (fun y : ℝ => (b:ℝ)^2*y) (Real.sq_sqrt (Nat.cast_nonneg c))]

private theorem root_order (c a b : ℕ) : lowerRoot c a b ≤ upperRoot c a b := by
  unfold lowerRoot upperRoot
  linarith only [show 0≤(b:ℝ)*Real.sqrt c by positivity]

/-- Doubled integral coordinates and norm of a totally positive conjugate
pair in the field of discriminant c. Both coordinates may coincide. -/
structure ConjugatePair (c : ℕ) where
  trace : ℕ
  coeff : ℕ
  norm : ℕ
  discriminant : trace^2=4*norm+c*coeff^2
  lower_pos : 0<lowerRoot c trace coeff

namespace ConjugatePair
variable {c : ℕ} (P : ConjugatePair c)

noncomputable abbrev hi := upperRoot c P.trace P.coeff
noncomputable abbrev lo := lowerRoot c P.trace P.coeff
noncomputable abbrev mass := 1/P.lo+1/P.hi
noncomputable abbrev gap := 1/P.lo-1/P.hi

theorem hi_pos : 0<P.hi := P.lower_pos.trans_le (root_order ..)
theorem product : P.hi*P.lo=P.norm := root_product P.discriminant
theorem norm_pos : 0<P.norm := by exact_mod_cast P.product ▸ mul_pos P.hi_pos P.lower_pos

theorem sum : (P.trace:ℝ)=P.hi+P.lo := by
  unfold ConjugatePair.hi ConjugatePair.lo upperRoot lowerRoot;ring

theorem difference : P.hi-P.lo=(P.coeff:ℝ)*Real.sqrt c := by
  unfold hi lo upperRoot lowerRoot
  ring

theorem mass_norm : P.mass*P.norm=P.trace := by
  rw [←P.product]
  unfold mass
  field_simp [P.lower_pos.ne',P.hi_pos.ne']
  linear_combination -P.sum

theorem gap_nonneg : 0≤P.gap := sub_nonneg.mpr (one_div_le_one_div_of_le P.lower_pos (root_order ..))

theorem gap_sq : P.gap^2=(c:ℝ)*P.coeff^2/P.norm^2 := by
  have gap : P.gap=(P.hi-P.lo)/(P.norm:ℝ) := by
    rw [←P.product]; unfold gap; field_simp [P.lower_pos.ne',P.hi_pos.ne']
  rw [gap,P.difference,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg c),mul_comm ((P.coeff:ℝ)^2)]

/-- The unit trace U converts the reciprocal gap squared to λ times the
squared mass of the complementary pair. -/
theorem gap_sq_weight {U : ℕ} (unit : (U:ℝ)=P.hi/P.lo+P.lo/P.hi) :
    P.gap^2=(((U:ℝ)-2)/(U+2))*P.mass^2 := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (U:ℝ)+2≠0),unit]
  unfold gap mass
  field_simp [P.lower_pos.ne',P.hi_pos.ne']
  ring

theorem coeff_pos (ord : P.lo<P.hi) : 0<P.coeff := by
  by_contra! zero
  have z : P.coeff=0 := by omega
  simp [ConjugatePair.hi,ConjugatePair.lo,upperRoot,lowerRoot,z] at ord

theorem mass_pos : 0 < P.mass := add_pos (one_div_pos.mpr P.lower_pos) (one_div_pos.mpr P.hi_pos)

theorem gap_pos (ord : P.lo < P.hi) : 0 < P.gap :=
  sub_pos.mpr (one_div_lt_one_div_of_lt P.lower_pos ord)

theorem mass_sq : P.mass^2 = P.gap^2 + 4/(P.norm : ℝ) := by
  rw [← P.product]
  unfold gap mass
  field_simp [P.lower_pos.ne', P.hi_pos.ne']
  ring

theorem mass_trace {U : ℕ} (unit : (U:ℝ) = P.hi/P.lo + P.lo/P.hi) :
    P.mass * P.trace = (U:ℝ) + 2 := by
  rw [unit, P.sum]
  unfold mass
  field_simp [P.lower_pos.ne', P.hi_pos.ne']
  ring

theorem trace_sq {U : ℕ} (unit : (U:ℝ) = P.hi/P.lo + P.lo/P.hi) :
    P.trace^2 = (U + 2) * P.norm := by
  have e : (P.trace:ℝ)^2 = ((U:ℝ) + 2) * P.norm := by
    rw [← P.mass_trace unit, mul_right_comm, P.mass_norm, pow_two]
  exact_mod_cast e

end ConjugatePair

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
  (pair : ∀ x : K,((Algebra.trace ℚ K x:ℚ):ℂ)=(x:ℂ)+τ x ∧
    ((Algebra.norm ℚ x:ℚ):ℂ)=(x:ℂ)*τ x)

include pair

/-- An ordered totally positive integral pair gives the natural trace,
norm and coefficient used in the finite profile enumeration. -/
theorem positive_pair {m : ℕ} (sf : Squarefree m) (large : 1<m)
    (rm : (Real.sqrt m:ℂ)∈K) (anti : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    {x y : ℝ} (xm : (x:ℂ)∈K) (xi : IsIntegral ℤ (x:ℂ)) (conj : τ (x:ℂ)=(y:ℂ))
    (yp : 0<y) (order : y≤x) :
    ∃ P : ConjugatePair (fundamentalDiscriminant m), P.hi=x ∧ P.lo=y ∧
      P.trace%2=(P.coeff*fundamentalDiscriminant m)%2 := by
  let c := fundamentalDiscriminant m
  have cp : 0<c := by unfold c fundamentalDiscriminant;split <;> omega
  have zc := integerCoordinates pair sf large rm anti xm xi
  rw [conj] at zc
  obtain ⟨z⟩ := zc
  obtain ⟨_,n,_,hn⟩ := quadratic_trace_norm_integers K pair xm xi
  have tr := z.sum
  have co := z.difference
  rw [conj] at hn
  have a : (z.trace:ℝ)=x+y := by exact_mod_cast tr
  have b : x-y=(z.coeff:ℝ)*Real.sqrt c := by exact_mod_cast co
  have norm : (n:ℝ)=x*y := by exact_mod_cast hn
  have tz : 0≤z.trace := by exact_mod_cast (a ▸ (show (0:ℝ)≤x+y by linarith) : (0:ℝ)≤z.trace)
  have bz : 0≤z.coeff := by
    have root : 0<Real.sqrt c := Real.sqrt_pos.mpr (by exact_mod_cast cp)
    exact_mod_cast (nonneg_of_mul_nonneg_left (b ▸ sub_nonneg.mpr order) root)
  have nz : 0≤n := by exact_mod_cast (norm ▸ (mul_pos (yp.trans_le order) yp).le : (0:ℝ)≤n)
  have tnat : (z.trace.toNat:ℝ)=z.trace := by exact_mod_cast Int.toNat_of_nonneg tz
  have bnat : (z.coeff.toNat:ℝ)=z.coeff := by exact_mod_cast Int.toNat_of_nonneg bz
  have nnat : (n.toNat:ℝ)=n := by exact_mod_cast Int.toNat_of_nonneg nz
  have high : upperRoot c z.trace.toNat z.coeff.toNat=x := by
    unfold upperRoot;rw [tnat,bnat,←b,a];ring
  have low : lowerRoot c z.trace.toNat z.coeff.toNat=y := by
    unfold lowerRoot;rw [tnat,bnat,←b,a];ring
  have disc : z.trace.toNat^2=4*n.toNat+c*z.coeff.toNat^2 := by
    exact_mod_cast (show (z.trace.toNat:ℝ)^2=4*n.toNat+c*z.coeff.toNat^2 by
      rw [tnat,bnat,nnat,a,norm]
      have eq := congrArg (·^2) b
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg c)] at eq
      linear_combination eq)
  refine ⟨⟨_,_,_,disc,by rw [low];exact yp⟩,high,low,?_⟩
  have par := z.parity
  exact_mod_cast (show ((z.trace.toNat:ℤ)%2)=(z.coeff.toNat*(c:ℤ))%2 by
    rwa [Int.toNat_of_nonneg tz,Int.toNat_of_nonneg bz])

/-- The upper complementary codegree divided by the lower one is a unit
of norm one. Its conjugate trace has the Pell coordinates of §3.4. -/
theorem complementary_unit {m : ℕ} (sf : Squarefree m) (large : 1<m)
    (rm : (Real.sqrt m:ℂ)∈K) (anti : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    {x y : ℝ} (xm : (x:ℂ)∈K) (dn : IsDNumber (x:ℂ)) (conj : τ (x:ℂ)=(y:ℂ))
    (yp : 0<y) (order : y<x) :
    ∃ U V : ℕ, (U:ℝ)=x/y+y/x ∧ 3≤U ∧ 0<V ∧ U^2=4+fundamentalDiscriminant m*V^2 ∧
      2*(x/y)=U+V*Real.sqrt (fundamentalDiscriminant m) := by
  have xp := yp.trans order
  have xm' := (trace_conjugate pair xm).1
  have back := (trace_conjugate pair xm).2
  rw [conj] at xm' back
  have ui := (isDNumber_iff_integral_ratios dn.1).mp dn τ.toRatAlgEquiv
  change IsIntegral ℤ ((x:ℂ)/τ (x:ℂ)) at ui
  rw [conj,←Complex.ofReal_div] at ui
  have um : ((x/y:ℝ):ℂ)∈K := by rw [Complex.ofReal_div];exact K.div_mem xm xm'
  have uc : τ ((x/y:ℝ):ℂ)=((y/x:ℝ):ℂ) := by rw [Complex.ofReal_div,Complex.ofReal_div,map_div₀,conj,back]
  have small : y/x<1 := (div_lt_one xp).mpr order
  have big : 1<x/y := (one_lt_div yp).mpr order
  obtain ⟨P,h,l,_⟩ := positive_pair pair sf large rm anti um ui uc (div_pos yp xp) (small.trans big).le
  have tsum : (P.trace:ℝ)=x/y+y/x := P.sum.trans (congrArg₂ (· + ·) h l)
  have norm : P.norm=1 := by
    have val := P.product
    rw [h,l] at val
    exact_mod_cast (show (P.norm:ℝ)=1 by rw [←val];field_simp [yp.ne',xp.ne'])
  have three : 3≤P.trace := by
    have two : (2:ℝ)<x/y+y/x := by
      apply (lt_of_mul_lt_mul_right (a:=x*y) ?_ (mul_pos xp yp).le)
      field_simp [yp.ne',xp.ne']
      nlinarith only [sq_pos_of_pos (sub_pos.mpr order)]
    rw [←tsum] at two
    exact_mod_cast two
  have vpos := P.coeff_pos (by rw [h,l]; exact small.trans big)
  refine ⟨_,_,tsum,three,vpos,by simpa [norm] using P.discriminant,?_⟩
  change (P.trace+(P.coeff:ℝ)*Real.sqrt (fundamentalDiscriminant m))/2=x/y at h
  linarith only [h]

/-- A nondegenerate weighted rational trace determines the conjugation of
the two column values, even when their character rows have repeated codegrees. -/
theorem column_conjugates {x y ξ ξ' : ℝ} (xm : (x:ℂ)∈K) (xy : x≠y)
    (xp : 0<x) (yp : 0<y) (conj : τ (x:ℂ)=(y:ℂ))
    (tr : ∃ t : ℚ,(t:ℝ)=ξ+ξ') (weight : ∃ s : ℚ,(s:ℝ)=ξ/x+ξ'/y) :
    (ξ:ℂ)∈K ∧ τ (ξ:ℂ)=(ξ':ℂ) := by
  obtain ⟨t,ht⟩ := tr
  obtain ⟨s,hs⟩ := weight
  have ym := (trace_conjugate pair xm).1
  have back := (trace_conjugate pair xm).2
  rw [conj] at ym back
  have formula {a b z z' : ℝ} (ap : a≠0) (bp : b≠0) (diff : a≠b)
      (tr : (t:ℝ)=z+z') (w : (s:ℝ)=z/a+z'/b) :
      (z:ℂ)=(a:ℂ)*((s:ℂ)*b-t)/(b-a) := by
    exact_mod_cast (show z=a*((s:ℝ)*b-t)/(b-a) by
      apply (eq_div_iff (sub_ne_zero.mpr diff.symm)).mpr
      field_simp [ap,bp] at w
      linear_combination -w + a*tr)
  have f := formula xp.ne' yp.ne' xy ht hs
  have f' := formula yp.ne' xp.ne' xy.symm (ht.trans (add_comm ..)) (hs.trans (add_comm ..))
  constructor
  · rw [f]
    exact K.div_mem (K.mul_mem xm (K.sub_mem (K.mul_mem (K.algebraMap_mem s) ym) (K.algebraMap_mem t))) (K.sub_mem ym xm)
  · rw [f,f',map_div₀,map_mul,map_sub,map_mul,map_sub,map_ratCast,map_ratCast,conj,back]

end CatLib.QuadraticCharacter
