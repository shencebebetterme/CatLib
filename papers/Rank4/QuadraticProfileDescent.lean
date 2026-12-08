module

public import papers.Rank4.QuadraticConductorUnits
public import papers.Rank4.QuadraticFibonacciProduct

/-! # The exceptional quadratic profile in §3.4

The strict Fourier bound on the two complementary signed codegrees eliminates
discriminants 8 and 12. Comparing the remaining ordinary and signed roots
leaves the Fibonacci product.
-/

@[expose] public section
namespace Papers.Rank4.QuadraticConductor
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Coordinates for a conjugate pair with nonnegative half-difference.
The trace is a and the difference between the conjugates is b√c. -/
noncomputable def upperRoot (c a b : ℕ) : ℝ := ((a:ℝ)+b*Real.sqrt c)/2
noncomputable def lowerRoot (c a b : ℕ) : ℝ := ((a:ℝ)-b*Real.sqrt c)/2

/-- Summing the squared differences of orthogonal conjugate character
rows proves the discriminant divides the trace of their codegrees. -/
theorem discriminant_dvd_character_trace {ι : Type*} [Fintype ι]
    {c a : ℕ} (x x' : ι → ℝ) (b : ι → ℤ)
    (coord : ∀ i, x i-x' i=(b i:ℝ)*Real.sqrt c)
    (orth : ∑ i,x i*x' i=0) (mass : (a:ℝ)=(∑ i,x i^2)+(∑ i,x' i^2)) :
    c∣a := by
  have tr : (a:ℝ)=∑ i,(x i-x' i)^2 := by
    rw [mass,←Finset.sum_add_distrib]
    have zero : (∑ i,2*(x i*x' i))=0 := by rw [←Finset.mul_sum,orth,mul_zero]
    calc
      _ = (∑ i, (x i^2+x' i^2)) - ∑ i,2*(x i*x' i) := by rw [zero,sub_zero]
      _ = _ := by
        rw [←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  simp only [coord,mul_pow,Real.sq_sqrt (Nat.cast_nonneg c),←Finset.sum_mul] at tr
  have div : (c:ℤ)∣(a:ℤ) := ⟨∑ i,b i^2,by exact_mod_cast (tr.trans (mul_comm ..))⟩
  exact_mod_cast div

private theorem root_product {c a b n : ℕ} (disc : a^2=4*n+c*b^2) :
    upperRoot c a b * lowerRoot c a b=n := by
  have h : (a:ℝ)^2=4*n+c*b^2 := by exact_mod_cast disc
  unfold upperRoot lowerRoot
  nlinarith only [h,congrArg (fun y : ℝ => (b:ℝ)^2*y) (Real.sq_sqrt (Nat.cast_nonneg c))]

private theorem root_order (c a b : ℕ) : lowerRoot c a b ≤ upperRoot c a b := by
  unfold lowerRoot upperRoot
  linarith only [show 0≤(b:ℝ)*Real.sqrt c by positivity]

/-- The signed profile corresponding to concrete conjugate roots in (1,9)
enters the first arithmetic enumeration. -/
theorem signed_dimension_row {c a b n : ℕ} (disc : DiscriminantRange c)
    (dvd : c∣a) (parity : a%2=(b*c)%2) (norm : a^2=4*n+c*b^2) (dn : n∣a^2)
    (low : 1<lowerRoot c a b) (high : upperRoot c a b<9) (pos : 0<n) :
    (c,a,b,n)∈dimensionRows := by
  unfold lowerRoot at low
  unfold upperRoot at high
  have root : (Real.sqrt c)^2=c := Real.sq_sqrt (Nat.cast_nonneg _)
  have nonneg : 0≤(b:ℝ)*Real.sqrt c := by positivity
  have lo : (2:ℝ)<a := by linarith only [low,nonneg]
  have hi : (a:ℝ)<18 := by linarith only [high,nonneg]
  have left : (b:ℝ)*Real.sqrt c<a-2 := by linarith only [low]
  have right : (b:ℝ)*Real.sqrt c<18-a := by linarith only [high]
  have cb (x : ℝ) (lt : (b:ℝ)*Real.sqrt c<x) : (c:ℝ)*b^2<x^2 := by
    have t := mul_self_lt_mul_self nonneg lt
    calc (c:ℝ)*b^2=((b:ℝ)*Real.sqrt c)^2 := by rw [mul_pow,root,mul_comm]
         _<x^2 := by simpa only [pow_two] using t
  have alo : 2<a := by exact_mod_cast lo
  have ahi : a<18 := by exact_mod_cast hi
  apply seven_dimensions disc dvd ⟨alo,ahi⟩ parity _ _ pos norm dn
  · exact_mod_cast (show (c*b^2:ℕ) < ((a-2:ℕ):ℝ)^2 by
      push_cast [Nat.cast_sub alo.le]; exact cb _ left)
  · exact_mod_cast (show (c*b^2:ℕ) < ((18-a:ℕ):ℝ)^2 by
      push_cast [Nat.cast_sub ahi.le]; exact cb _ right)

/-- The signed characters outside the dimension orbit contribute their
reciprocal gap squared, c j²/m². Equality with 4/c is impossible in
(3.9) since the ordinary reciprocal gap is strictly positive. -/
theorem signed_profile_gap {c j m : ℕ} {d D : ℝ} (cp : 0<c) (mp : 0<m)
    (positive : 0<D) (both : 2*D^2+d^2+(c:ℝ)*j^2/m^2≤4/c) :
    c^2*j^2<4*m^2 := by
  have strong : (c:ℝ)*j^2/m^2<4/c := by nlinarith only [both,sq_pos_of_pos positive,sq_nonneg d]
  have mpos : 0<(m:ℝ)^2 := by positivity
  have cpos : (0:ℝ)<c := by exact_mod_cast cp
  have eq := (div_lt_div_iff₀ mpos cpos).mp strong
  exact_mod_cast (show (c:ℝ)^2*j^2<4*m^2 by linarith only [eq])

/-- Once the upper signed dimension is below nine, the ordered ordinary
and signed traces and norms are forced. In particular E=5 and
D=(15+5√5)/2. -/
theorem unique_quadratic_profile {c a b n h j m A B l : ℕ}
    (dim : (c,a,b,n)∈dimensionRows) (compNorm : m∣n) (compPos : 0<j ∧ 0<m)
    (mass : n*h=m*(n-a)) (compDisc : h^2=4*m+c*j^2)
    (gap : c^2*j^2<4*m^2) (fpNorm : l∣n) (fpTrace : A<l) (fpPos : 0<B)
    (fpDiv : c∣A) (fpDisc : A^2=4*l+c*B^2)
    (different : ¬(a=A ∧ b=B)) :
    (c,a,b,n,A,B,l)=(5,10,0,25,15,5,25) := by
  have rows := four_profiles dim compNorm compPos mass compDisc
  simp only [signedRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rows
  rcases rows with r|r|r|r
  all_goals rcases r with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  · have ordinary := ordinary_profiles (Or.inr rfl) fpNorm fpTrace fpPos fpDiv fpDisc
    norm_num [Prod.mk.injEq] at ordinary ⊢
    omega
  · have ordinary := ordinary_profiles (Or.inl rfl) fpNorm fpTrace fpPos fpDiv fpDisc
    norm_num [Prod.mk.injEq] at ordinary ⊢
    omega
  all_goals norm_num at gap

/-- The final quadratic profile forces the Fibonacci product and gives a
spherical structure on the input category. -/
theorem fibonacci_product_of_profiles {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (rank : Fintype.card (SimpleClass C)=4)
    {c a b n h j m A B l : ℕ}
    (dim : (c,a,b,n)∈dimensionRows) (compNorm : m∣n) (compPos : 0<j ∧ 0<m)
    (mass : n*h=m*(n-a)) (compDisc : h^2=4*m+c*j^2) (gap : c^2*j^2<4*m^2)
    (fpNorm : l∣n) (fpTrace : A<l) (fpPos : 0<B) (fpDiv : c∣A) (fpDisc : A^2=4*l+c*B^2)
    (fp : fusionGlobalFPDim (C:=C) ℂ=upperRoot c A B)
    (order : upperRoot c a b < fusionGlobalFPDim (C:=C) ℂ) :
    Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  have diff : ¬(a=A ∧ b=B) := by
    rintro ⟨rfl,rfl⟩
    rw [fp] at order
    exact order.false
  have eq := unique_quadratic_profile dim compNorm compPos mass compDisc gap fpNorm fpTrace fpPos fpDiv fpDisc diff
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  apply fibonacci_product_of_quadratic_profile sd rank
  rw [fp]
  unfold upperRoot
  norm_num
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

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

theorem mass_norm : P.mass*P.norm=P.trace := by
  rw [←P.product]
  unfold mass
  field_simp [P.lower_pos.ne',P.hi_pos.ne']
  have sum : P.hi+P.lo=P.trace := by unfold hi lo upperRoot lowerRoot; ring
  linear_combination sum

theorem gap_nonneg : 0≤P.gap := sub_nonneg.mpr (one_div_le_one_div_of_le P.lower_pos (root_order ..))

theorem gap_sq : P.gap^2=(c:ℝ)*P.coeff^2/P.norm^2 := by
  have diff : P.hi-P.lo=(P.coeff:ℝ)*Real.sqrt c := by unfold hi lo upperRoot lowerRoot; ring
  have gap : P.gap=(P.hi-P.lo)/(P.norm:ℝ) := by
    rw [←P.product]; unfold gap; field_simp [P.lower_pos.ne',P.hi_pos.ne']
  rw [gap,diff,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg c),mul_comm ((P.coeff:ℝ)^2)]

/-- The unit trace U converts the reciprocal gap squared to λ times the
squared mass of the complementary pair. -/
theorem gap_sq_weight {U : ℕ} (unit : (U:ℝ)=P.hi/P.lo+P.lo/P.hi) :
    P.gap^2=(((U:ℝ)-2)/(U+2))*P.mass^2 := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (U:ℝ)+2≠0),unit]
  unfold gap mass
  field_simp [P.lower_pos.ne',P.hi_pos.ne']
  ring

end ConjugatePair

/-- The two conductor estimates force the traces and coefficients of both
global dimensions. This arithmetic calculation uses only the input pairs. -/
theorem profile_of_conductor_estimates
    {c U V : ℕ} (disc : DiscriminantRange c) (E F G : ConjugatePair c)
    (signed : E.mass+G.mass=1) (ordinary : F.mass<1) (order : E.hi<F.hi)
    (minE : 1<E.lo) (parity : E.trace%2=(E.coeff*c)%2)
    (divE : c∣E.trace) (divF : c∣F.trace) (dn : E.norm∣E.trace^2)
    (gNorm : G.norm∣E.norm) (fNorm : F.norm∣E.norm) (gIrr : 0<G.coeff) (fIrr : 0<F.coeff)
    (ratioTrace : ∃ t : ℤ,E.hi/F.hi+E.lo/F.lo=(t:ℝ))
    (unit : (U:ℝ)=G.hi/G.lo+G.lo/G.hi) (trace : 3≤U) (unitIrr : 0<V)
    (pell : U^2=4+c*V^2) (short : ShortFunctional c U V)
    (both : 2*F.gap^2+E.gap^2+G.gap^2≤4/(c:ℝ))
    (onlySigned : E.gap^2+G.gap^2≤(c.gcd 4:ℕ)/(c:ℝ))
: c=5 ∧ E.hi=5 ∧ F.hi=(15+5*Real.sqrt 5)/2 := by
  obtain ⟨t,ht⟩ := ratioTrace
  obtain ⟨k,hk⟩ := fNorm
  have fk : (E.norm:ℝ)=F.norm*k := by exact_mod_cast hk
  have kp : 0<k := by
    by_contra! hn
    have := E.norm_pos
    rw [show k=0 by omega,mul_zero] at hk
    omega
  let x := E.hi/F.hi
  let r := E.lo/F.lo
  have norm : x*r=k := by
    unfold x r
    rw [div_mul_div_comm,E.product,F.product]
    exact (div_eq_iff (by exact_mod_cast F.norm_pos.ne')).mpr (fk.trans (mul_comm ..))
  have xp : 0<x := div_pos E.hi_pos F.hi_pos
  have rp : 0<r := div_pos E.lower_pos F.lower_pos
  have small : x<1 := (div_lt_one F.hi_pos).mpr order
  have r2 := conjugate_ratio_gap xp small rp kp ht norm
  have rx : x≤r := by
    have one : (1:ℝ)≤k := by exact_mod_cast kp
    nlinarith only [one,norm,mul_pos (sub_pos.mpr small) rp,small]
  have tilt : r*E.gap≤F.gap := by
    have eq : F.gap-r*E.gap=(r-x)/E.hi := by
      unfold ConjugatePair.gap r x
      field_simp [F.lower_pos.ne',F.hi_pos.ne',E.lower_pos.ne',E.hi_pos.ne']
      ring
    exact sub_nonneg.mp (eq ▸ div_nonneg (sub_nonneg.mpr rx) E.hi_pos.le)
  have gap : 14*E.gap^2≤2*F.gap^2+E.gap^2 := by
    have sq := mul_self_le_mul_self (mul_nonneg rp.le E.gap_nonneg) tilt
    nlinarith only [sq,mul_le_mul_of_nonneg_right r2 (sq_nonneg E.gap)]
  have mass : E.gap+G.mass=1-2/E.hi := by
    unfold ConjugatePair.gap
    unfold ConjugatePair.mass at signed
    unfold ConjugatePair.mass
    linear_combination signed
  have weights := unit_weights trace unitIrr pell short
  rw [G.gap_sq_weight unit] at onlySigned
  have allWeights := both
  rw [G.gap_sq_weight unit] at allWeights
  have high := signed_dimension_lt_nine disc mass gap allWeights onlySigned
    weights.1 weights.2.1 weights.2.2.1 weights.2.2.2.1 weights.2.2.2.2
  have row := signed_dimension_row disc divE parity E.discriminant dn minE high E.norm_pos
  have cp : 0<c := by rcases disc with h|h|h|h|h <;> omega
  have large : 0<F.gap := by
    have fn := F.norm_pos
    have sq : 0<F.gap^2 := by rw [F.gap_sq]; positivity
    exact lt_of_le_of_ne F.gap_nonneg (by rintro eq; rw [←eq] at sq; norm_num at sq)
  have gapStrict := signed_profile_gap cp G.norm_pos large (G.gap_sq ▸ both)
  have massEq : E.norm*G.trace=G.norm*(E.norm-E.trace) := by
    have lhs := E.mass_norm
    have rhs := G.mass_norm
    have eq : (E.norm:ℝ)*G.trace=(G.norm:ℝ)*((E.norm:ℝ)-E.trace) := by
      rw [←lhs,←rhs]; linear_combination -(E.norm:ℝ)*G.norm*signed.symm
    have lt : E.trace<E.norm := by
      have le : E.mass<1 := by unfold ConjugatePair.mass at signed ⊢; linarith [one_div_pos.mpr G.lower_pos,one_div_pos.mpr G.hi_pos]
      exact_mod_cast (show (E.trace:ℝ)<E.norm by nlinarith only [lhs,mul_lt_mul_of_pos_right le (show 0<(E.norm:ℝ) by exact_mod_cast E.norm_pos)])
    exact_mod_cast (show (E.norm:ℝ)*G.trace=G.norm*((E.norm-E.trace:ℕ):ℝ) by simpa [Nat.cast_sub lt.le] using eq)
  have fTrace : F.trace<F.norm := by
    exact_mod_cast (show (F.trace:ℝ)<F.norm by
      nlinarith only [F.mass_norm,mul_lt_mul_of_pos_right ordinary (show 0<(F.norm:ℝ) by exact_mod_cast F.norm_pos)])
  have different : ¬(E.trace=F.trace ∧ E.coeff=F.coeff) := by
    rintro ⟨a,b⟩
    simp only [ConjugatePair.hi,a,b,lt_self_iff_false] at order
  have final := unique_quadratic_profile row gNorm ⟨gIrr,G.norm_pos⟩ massEq G.discriminant gapStrict
    ⟨k,hk⟩ fTrace fIrr divF F.discriminant different
  simp only [Prod.mk.injEq] at final
  obtain ⟨d,et,ec,_,ft,fc,_⟩ := final
  refine ⟨d,?_,?_⟩
  · norm_num [ConjugatePair.hi,upperRoot,et,ec,d]
  · norm_num [ConjugatePair.hi,upperRoot,ft,fc,d]

/-- Section 3.4 from the two conductor estimates. Here E is the signed
dimension pair, F the ordinary Perron pair and G the complementary signed
pair. The remaining inputs are quadratic-integer coordinates, the two
induction norm divisibilities and the trace of the dimension ratio.
The proof computes the two global dimensions and identifies the based ring. -/
theorem fibonacci_product_of_conductor_estimates {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (rank : Fintype.card (SimpleClass C)=4)
    {c U V : ℕ} (disc : DiscriminantRange c) (E F G : ConjugatePair c)
    (signed : E.mass+G.mass=1) (ordinary : F.mass<1) (order : E.hi<F.hi)
    (minE : 1<E.lo) (parity : E.trace%2=(E.coeff*c)%2)
    (divE : c∣E.trace) (divF : c∣F.trace) (dn : E.norm∣E.trace^2)
    (gNorm : G.norm∣E.norm) (fNorm : F.norm∣E.norm) (gIrr : 0<G.coeff) (fIrr : 0<F.coeff)
    (ratioTrace : ∃ t : ℤ,E.hi/F.hi+E.lo/F.lo=(t:ℝ))
    (unit : (U:ℝ)=G.hi/G.lo+G.lo/G.hi) (trace : 3≤U) (unitIrr : 0<V)
    (pell : U^2=4+c*V^2) (short : ShortFunctional c U V)
    (both : 2*F.gap^2+E.gap^2+G.gap^2≤4/(c:ℝ))
    (onlySigned : E.gap^2+G.gap^2≤(c.gcd 4:ℕ)/(c:ℝ))
    (fp : fusionGlobalFPDim (C:=C) ℂ=F.hi) :
    E.hi=5 ∧ fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2 ∧
      Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  obtain ⟨_,dim,perron⟩ := profile_of_conductor_estimates disc E F G signed ordinary order minE parity
    divE divF dn gNorm fNorm gIrr fIrr ratioTrace unit trace unitIrr pell short both onlySigned
  have p := fp.trans perron
  refine ⟨dim,p,fibonacci_product_of_quadratic_profile sd rank ?_⟩
  rw [p]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

end Papers.Rank4.QuadraticConductor
