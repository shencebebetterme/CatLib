/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:18:04 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import CatLib.NumberTheory.DNumberQuotientNorm
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Data.Nat.Prime.Int

/-! # Integral traces and norms of the two quadratic embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open IntermediateField
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

/-- The two embeddings in a quadratic field are determined once an
automorphism moving one field element is given. -/
theorem quadratic_embedding_pair_of_move (L : IntermediateField ℚ ℂ)
    (degree : Module.finrank ℚ L = 2) {d : ℂ} (hd : d ∈ L)
    {τ : ℂ ≃+* ℂ} (move : τ d ≠ d) :
    ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z := by
  classical
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  let f := τ.toRatAlgEquiv.toAlgHom.comp L.val
  have sep : f ≠ L.val := fun h => move (DFunLike.congr_fun h (⟨d,hd⟩ : L))
  let v : Fin 2 → (L →ₐ[ℚ] ℂ) := ![L.val,f]
  have inj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v,Ne.symm sep]
  have card : Fintype.card (Fin 2) = Fintype.card (L →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,←Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,degree]
  let σ := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨inj,card⟩)
  intro z
  constructor
  · change algebraMap ℚ ℂ (Algebra.trace ℚ L z) = _
    exact (trace_eq_sum_embeddings ℂ (x := z)).trans ((σ.sum_comp (fun f => f z)).symm.trans (Fin.sum_univ_two _))
  · change algebraMap ℚ ℂ (Algebra.norm ℚ z) = _
    exact (Algebra.norm_eq_prod_embeddings ℚ ℂ z).trans ((σ.prod_comp (fun f => f z)).symm.trans (Fin.prod_univ_two _))

/-- The nonidentity embedding of a quadratic subfield may be chosen as a
complex automorphism. The sum and product formulas hold for every field element. -/
theorem quadratic_embedding_pair (L : IntermediateField ℚ ℂ) (degree : Module.finrank ℚ L = 2)
    {d : ℂ} (hd : d ∈ L) (irr : ¬ ∃ q : ℚ, (q : ℂ) = d) :
    ∃ τ : ℂ ≃+* ℂ, τ d ≠ d ∧ ∀ z : L,
      ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z := by
  classical
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  have alg : d ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨d,hd⟩ : L)).map L.val)
  obtain ⟨τ,move⟩ := exists_complex_aut_moving alg irr
  exact ⟨τ, move, quadratic_embedding_pair_of_move L degree hd move⟩

/-- Both quadratic coefficients of an algebraic integer are rational integers. -/
theorem quadratic_trace_norm_integers (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {τ : ℂ ≃+* ℂ} (pair : ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    {x : ℂ} (hx : x ∈ L) (hi : IsIntegral ℤ x) :
    ∃ a b : ℤ, (a : ℂ) = x+τ x ∧ (b : ℂ) = x*τ x := by
  let z : L := ⟨x,hx⟩
  have int : IsIntegral ℤ z := (isIntegral_algebraMap_iff (B := ℂ)).mp hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) int)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ int)
  change (a : ℚ) = Algebra.trace ℚ L z at ha
  change (b : ℚ) = Algebra.norm ℚ z at hb
  refine ⟨a,b,?_,?_⟩
  · exact (show (a : ℂ) = ((Algebra.trace ℚ L z : ℚ) : ℂ) by exact_mod_cast ha).trans (pair z).1
  · exact (show (b : ℂ) = ((Algebra.norm ℚ z : ℚ) : ℂ) by exact_mod_cast hb).trans (pair z).2

/-- The quadratic trace formula puts the conjugate back in the same field
and makes conjugation an involution there. -/
theorem trace_conjugate {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {z : ℂ} (hz : z∈K) : τ z ∈ K ∧ τ (τ z)=z := by
  let a := Algebra.trace ℚ K (⟨z,hz⟩ : K)
  have tr : (a:ℂ)=z+τ z := (pair ⟨z,hz⟩).1
  have eq : τ z = (a:ℂ)-z := by linear_combination -tr
  have other := congrArg τ tr
  simp only [map_ratCast,map_add] at other
  exact ⟨eq ▸ K.sub_mem (K.algebraMap_mem a) hz,by linear_combination tr-other⟩

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
    (pair : ∀ x : K, ((Algebra.trace ℚ K x:ℚ):ℂ)=(x:ℂ)+τ x ∧ ((Algebra.norm ℚ x:ℚ):ℂ)=(x:ℂ)*τ x)

include pair

/-- A fixed quadratic algebraic integer is a rational integer. -/
theorem quadratic_fixed_integer {x : ℂ} (mem : x∈K) (int : IsIntegral ℤ x) (fixed : τ x=x) :
    ∃ t : ℤ,(t:ℂ)=x := by
  obtain ⟨t,_,tr,_⟩ := quadratic_trace_norm_integers K pair mem int
  rw [fixed] at tr
  have val : ((t/2:ℚ):ℂ)=x := by push_cast;linear_combination (1/2:ℂ)*tr
  have rat : IsIntegral ℤ (t/2:ℚ) := (isIntegral_algebraMap_iff (B:=ℂ)).mp
    (show IsIntegral ℤ ((t/2:ℚ):ℂ) by rwa [val])
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  exact ⟨v,(show (v:ℂ)=((t/2:ℚ):ℂ) by exact_mod_cast hv).trans val⟩

/-- A quadratic d-number of trace T and norm L satisfies L ∣ T². -/
theorem quadratic_norm_divides_trace_sq {x : ℂ} (mem : x∈K) (nz : x≠0)
    (dnum : IsDNumber x) {T L : ℤ} (sum : (T:ℂ)=x+τ x) (prod : (L:ℂ)=x*τ x) : L∣T^2 := by
  have cp := trace_conjugate pair mem
  obtain ⟨z,_,tr,_⟩ := quadratic_trace_norm_integers K pair (K.div_mem mem cp.1)
    ((isDNumber_iff_integral_ratios dnum.1).mp dnum τ.toRatAlgEquiv)
  rw [map_div₀,cp.2] at tr
  have ne : τ x≠0 := (_root_.map_ne_zero τ).mpr nz
  field_simp [nz,ne] at tr
  refine ⟨z+2,?_⟩
  exact_mod_cast (show (T:ℂ)^2=L*((z:ℂ)+2) by rw [sum,prod];linear_combination -tr)

/-- The product of discriminants of two pairs in the same quadratic
field is an integer square. -/
theorem quadratic_discriminant_product {x y : ℂ} (xm : x∈K) (ym : y∈K)
    (xi : IsIntegral ℤ x) (yi : IsIntegral ℤ y) {T L z k : ℤ} (sx : (T:ℂ)=x+τ x)
    (px : (L:ℂ)=x*τ x) (sy : (z:ℂ)=y+τ y) (py : (k:ℂ)=y*τ y) :
    ∃ b : ℤ,b^2=(T^2-4*L)*(z^2-4*k) := by
  have hx := trace_conjugate pair xm
  have hy := trace_conjugate pair ym
  let v := (x-τ x)*(y-τ y)
  have vi : IsIntegral ℤ v := (xi.sub (xi.map τ.toRingHom.toIntAlgHom)).mul (yi.sub (yi.map τ.toRingHom.toIntAlgHom))
  obtain ⟨b,hb⟩ := quadratic_fixed_integer pair (K.mul_mem (K.sub_mem xm hx.1) (K.sub_mem ym hy.1)) vi
    (by rw [map_mul,map_sub,map_sub,hx.2,hy.2];ring)
  refine ⟨b,?_⟩
  exact_mod_cast (show (b:ℂ)^2=((T:ℂ)^2-4*L)*((z:ℂ)^2-4*k) by rw [hb,sx,sy,px,py];ring)

/-- For discriminant five, the trace of the codegrees of two conjugate
orthogonal integral characters is divisible by five. -/
theorem five_dvd_conjugate_character_trace {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (mem : ∀ i,a i∈K) (int : ∀ i,IsIntegral ℤ (a i)) (orth : ∑ i,a i*τ (a i)=0)
    {r : ℂ} (rm : r∈K) (ri : IsIntegral ℤ r) (rs : r^2=5) (anti : τ r= -r)
    {T : ℤ} (mass : (T:ℂ)=(∑ i,a i^2)+(∑ i,(τ (a i))^2)) : 5∣T := by
  let v i := a i-τ (a i)
  have vm i : v i∈K := K.sub_mem (mem i) (trace_conjugate pair (mem i)).1
  have vi i : IsIntegral ℤ (v i) := (int i).sub ((int i).map τ.toRingHom.toIntAlgHom)
  have vc i : τ (v i)= -v i := by dsimp [v];rw [map_sub,(trace_conjugate pair (mem i)).2];ring
  have entry (i) : ∃ n : ℤ,(v i)^2=5*(n:ℂ) := by
    obtain ⟨b,hb⟩ := quadratic_fixed_integer pair (K.mul_mem (vm i) rm) ((vi i).mul ri)
      (by rw [map_mul,vc,anti,neg_mul_neg])
    obtain ⟨c,hc⟩ := quadratic_fixed_integer pair (x:=(v i)^(2:ℕ)) (K.toSubalgebra.pow_mem (vm i) 2) ((vi i).pow 2)
      (by rw [map_pow,vc,neg_sq])
    have eq : b^2=5*c := by exact_mod_cast (show (b:ℂ)^2=5*c by rw [hb,hc,mul_pow,rs,mul_comm])
    have dvd : (5:ℤ)∣b^2 := ⟨c,eq⟩
    have prime : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
    obtain ⟨m,hm⟩ := prime.dvd_of_dvd_pow dvd
    have cm : c=5*m^2 := by rw [hm] at eq;nlinarith only [eq]
    exact ⟨m^2,by rw [←hc,cm];push_cast;ring⟩
  choose n hn using entry
  have total : (T:ℂ)=∑ i,(v i)^2 := by
    simp only [v,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have z : ∑ i,2*a i*τ (a i)=0 := by simp only [mul_assoc,←Finset.mul_sum,orth,mul_zero]
    rw [z,sub_zero,mass]
  refine ⟨∑ i,n i,?_⟩
  exact_mod_cast (show (T:ℂ)=5*(∑ i,(n i:ℂ)) by rw [total];simp only [hn,Finset.mul_sum])

omit pair

/-- A nonrational real pair with rational integral trace and norm has
strictly positive nonsquare discriminant. -/
theorem quadratic_pair_discriminant {x y : ℝ} {T L : ℕ} (sum : (T:ℝ)=x+y) (prod : (L:ℝ)=x*y)
    (diff : x≠y) (irr : ¬∃ q : ℚ,(q:ℝ)=x) :
    4*L<T^2 ∧ ¬IsSquare (T^2-4*L) := by
  have delta : (T:ℝ)^2-4*L=(x-y)^2 := by rw [sum,prod];ring
  have dp : (4:ℝ)*L<(T:ℝ)^2 := by linarith only [delta,sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
  have dn : 4*L<T^2 := by exact_mod_cast dp
  refine ⟨dn,?_⟩
  rintro ⟨n,hn⟩
  have r : (T:ℝ)^2-4*L=(n:ℝ)^2 := by
    have rn : ((T^2-4*L:ℕ):ℝ)=(n:ℝ)^2 := by exact_mod_cast (show T^2-4*L=n^2 by simpa [sq] using hn)
    simpa only [Nat.cast_sub dn.le,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using rn
  have fact : (x-y-n)*(x-y+n)=0 := by linear_combination -delta+r
  apply irr
  rcases mul_eq_zero.mp fact with a|a
  · exact ⟨(T+n:ℚ)/2,by push_cast;linarith only [a,sum]⟩
  · exact ⟨(T-n:ℚ)/2,by push_cast;linarith only [a,sum]⟩

/-- The large root of the norm-k quotient has trace at least k+2. -/
theorem quadratic_quotient_trace_lower {u : ℝ} {z : ℤ} {k : ℕ} (kp : 0<k) (low : (k:ℝ)<u)
    (trace : u+k/u=z) : (k:ℤ)+2≤z := by
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have up : 0<u := by linarith only [k1,low]
  field_simp [up.ne'] at trace
  have p : (k:ℝ)+1<z := by
    apply (lt_of_mul_lt_mul_right (a:=u) ?_ up.le)
    nlinarith only [trace,mul_pos (sub_pos.mpr low) (sub_pos.mpr (k1.trans_lt low))]
  have p' : (k:ℤ)+1<z := by exact_mod_cast p
  omega

end CatLib.QuadraticCharacter
