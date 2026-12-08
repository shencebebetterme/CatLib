module

public import papers.Rank4.QuadraticIntegerCoordinates
public import papers.Rank4.QuadraticProfileDescent

/-! # Arithmetical consequences of the quadratic field of character values -/
@[expose] public section
noncomputable section
namespace Papers.Rank4.QuadraticConductor
open CatLib CatLib.RankFour IntermediateField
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
  obtain ⟨_,n,_,hn⟩ := RankThree.quadratic_trace_norm_integers K pair xm xi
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

/-- Orthogonality and the discriminant coordinates give c dividing the trace
of the codegree for either distinguished pair of character rows. -/
theorem trace_dvd_of_conjugate_rows {ι : Type*} [Fintype ι] {m : ℕ} (sf : Squarefree m)
    (large : 1<m) (rm : (Real.sqrt m:ℂ)∈K) (anti : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    (x : ι → ℂ) (mem : ∀ i,x i∈K) (int : ∀ i,IsIntegral ℤ (x i))
    (orth : ∑ i,x i*τ (x i)=0) {a : ℕ}
    (mass : (a:ℂ)=(∑ i,x i^2)+(∑ i,τ (x i)^2)) :
    fundamentalDiscriminant m ∣ a := by
  let c := fundamentalDiscriminant m
  classical
  have coord (i) : x i-τ (x i)=((integerCoordinates pair sf large rm anti (mem i) (int i)).some.coeff:ℂ)*(Real.sqrt c:ℂ) :=
    (integerCoordinates pair sf large rm anti (mem i) (int i)).some.difference
  let b (i) := (integerCoordinates pair sf large rm anti (mem i) (int i)).some.coeff
  have tr : (a:ℂ)=∑ i,(x i-τ (x i))^2 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have zero : (∑ i,2*x i*τ (x i))=0 := by simp only [mul_assoc,←Finset.mul_sum,orth,mul_zero]
    rw [zero,sub_zero,mass]
  have sq : (Real.sqrt c:ℂ)^2=(c:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg c)
  simp only [coord,mul_pow,sq,←Finset.sum_mul] at tr
  have div : (c:ℤ)∣(a:ℤ) := ⟨∑ i,b i^2,by exact_mod_cast tr.trans (mul_comm ..)⟩
  exact_mod_cast div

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
  have tsum : (P.trace:ℝ)=x/y+y/x := by rw [←h,←l];unfold ConjugatePair.hi ConjugatePair.lo upperRoot lowerRoot;ring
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
  have vpos : 0<P.coeff := by
    by_contra! z
    have hz : P.coeff=0 := by omega
    have eq : P.hi=P.lo := by simp [ConjugatePair.hi,ConjugatePair.lo,upperRoot,lowerRoot,hz]
    rw [h,l] at eq
    linarith only [small,big,eq]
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

/-- The Perron column, together with the strict reciprocal-mass comparison,
supplies the least-unit exclusion and its complete Pell data. -/
theorem perron_column_unit {m : ℕ} (sf : Squarefree m) (large : 1<m)
    (rm : (Real.sqrt m:ℂ)∈K) (anti : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    {x y ξ ξ' : ℝ} (xm : (x:ℂ)∈K) (dn : IsDNumber (x:ℂ)) (conj : τ (x:ℂ)=(y:ℂ))
    (yp : 0<y) (order : y<x) (ip : IsIntegral ℤ (ξ:ℂ))
    (hp : 0<ξ) (hp' : 0<ξ') (tr : ∃ t : ℚ,(t:ℝ)=ξ+ξ')
    (weight : ∃ s : ℚ,(s:ℝ)=ξ/x+ξ'/y) (lt : ξ/x+ξ'/y<1/x+1/y) :
    ∃ U V : ℕ, (U:ℝ)=x/y+y/x ∧ 3≤U ∧ 0<V ∧ U^2=4+fundamentalDiscriminant m*V^2 ∧
      ShortFunctional (fundamentalDiscriminant m) U V := by
  obtain ⟨U,V,ut,t3,vp,pell,uc⟩ := complementary_unit pair sf large rm anti xm dn conj yp order
  have xp := yp.trans order
  obtain ⟨zm,zc⟩ := column_conjugates pair xm order.ne' xp yp conj tr weight
  have z := integerCoordinates pair sf large rm anti zm ip
  rw [zc] at z
  obtain ⟨z⟩ := z
  have a : (z.trace:ℝ)=ξ+ξ' := by exact_mod_cast z.sum
  have b : ξ-ξ'=(z.coeff:ℝ)*Real.sqrt (fundamentalDiscriminant m) := by exact_mod_cast z.difference
  refine ⟨U,V,ut,t3,vp,pell,shortFunctional_of_trace z.parity pell (x/y) ξ ξ' uc ?_ ?_ ?_ ?_⟩
  · linarith only [a,b]
  · linarith only [a,b]
  · positivity
  · have eq : (ξ+(x/y)*ξ')/(1+x/y)=(ξ/x+ξ'/y)/(1/x+1/y) := by
      field_simp [xp.ne',yp.ne']
    rw [eq]
    exact (div_lt_one (by positivity)).mpr lt

end Papers.Rank4.QuadraticConductor
