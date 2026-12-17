/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:15:36 +08:00
-/
module

public import CatLib.Classification.RankFour.SignedTwoBounds

/-! # The unbounded signed codegree-three complement

The integral trace of the perpendicular coordinate is a multiple of six.
Its discriminant and the discriminant of the dimension quotient have
square product. Reducing this identity modulo 16 and 27 leaves a single
possible norm and trace. The second-moment inequality excludes that pair.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField

private theorem residues : ∀ k z : Fin 8, 1≤k.val → k.val≤6 → k.val+2≤z.val →
    (∃ b j : ZMod 16,b^2=((z.val:ZMod 16)^2-4*k.val)*(36*j^2+24)) →
    (∃ b j : ZMod 27,b^2=((z.val:ZMod 27)^2-4*k.val)*(36*j^2+24)) →
    k.val=3 ∧ z.val=6 := by decide +kernel

private theorem quotient_pair {k : ℕ} {z j b : ℤ} (kp : 0<k) (kr : k≤6)
    (lower : (k:ℤ)+2≤z) (upper : z≤7) (sq : b^2=(z^2-4*k)*(36*j^2+24)) : k=3 ∧ z=6 := by
  let K : Fin 8 := ⟨k,by omega⟩
  let Z : Fin 8 := ⟨z.toNat,by omega⟩
  have eq : (Z.val:ℤ)=z := Int.toNat_of_nonneg (by omega)
  have cast (n : ℕ) : (b:ZMod n)^2=((Z.val:ZMod n)^2-4*K.val)*(36*(j:ZMod n)^2+24) := by
    have a := congrArg (Int.castRingHom (ZMod n)) sq
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at a
    simpa [K,←eq] using a
  obtain ⟨a,c⟩ := residues K Z kp kr (by dsimp [K,Z];omega) ⟨b,j,cast 16⟩ ⟨b,j,cast 27⟩
  exact ⟨a,by omega⟩

private theorem quotient_trace_bounds {k : ℕ} {z : ℤ} {u : ℝ} (kp : 0<k)
    (lower : (k:ℝ)<u) (upper : u<13/2) (trace : u+k/u=z) : k≤6 ∧ (k:ℤ)+2≤z ∧ z≤7 := by
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have pos : 0<u := zero_lt_one.trans (k1.trans_lt lower)
  have small : (k:ℝ)/u<1 := (div_lt_one pos).mpr lower
  have z8 : (z:ℝ)<8 := by linarith only [upper,small,trace]
  have k7 : (k:ℝ)<7 := by linarith only [upper,lower]
  have large : (k:ℝ)+1<z := by
    have poly : u^2+k=(z:ℝ)*u := by field_simp at trace;nlinarith only [trace]
    by_contra! no
    nlinarith only [poly,mul_pos (sub_pos.mpr (k1.trans_lt lower)) (sub_pos.mpr lower),
      mul_le_mul_of_nonneg_right no pos.le]
  have : (k:ℤ)+1<z := by exact_mod_cast large
  have : z<8 := by exact_mod_cast z8
  have : k<7 := by exact_mod_cast k7
  omega

private theorem trace_three_even_six {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {Q : FixedQuotient} {E e : ℝ} (row : FixedQuadraticRow Q K τ E e)
    {r t : ℤ} (χ : Q.Character (r:ℂ) (t:ℂ)) (three : 2+r^2+t^2=3)
    (left : row.x≠r ∨ row.y≠t) (right : τ row.x≠r ∨ τ row.y≠t)
    (div2 : IsIntegral ℤ ((E:ℂ)/2)) (div3 : IsIntegral ℤ ((E:ℂ)/3))
    {u : ℝ} {k : ℕ} {z : ℤ} (um : (u:ℂ)∈K) (ui : IsIntegral ℤ (u:ℂ))
    (uc : τ (u:ℂ)=(k:ℂ)/(u:ℂ)) (pos : 0<u) (trace : u+k/u=z) :
    ∃ j b : ℤ,b^2=(z^2-4*k)*(36*j^2+24) := by
  let v := (t:ℂ)*row.x-r*row.y
  have vm : v∈K := K.sub_mem (K.mul_mem (K.intCast_mem t) row.x_mem) (K.mul_mem (K.intCast_mem r) row.y_mem)
  have vi : IsIntegral ℤ v := ((isIntegral_intCast t).mul (FixedQuotient.x_integral row.character)).sub
    ((isIntegral_intCast r).mul (FixedQuotient.x_integral (row.character.swap Q)))
  have H := row.character.orthogonal Q χ left
  have J := (row.character.map τ).orthogonal Q χ right
  have R := row.character.orthogonal Q (row.character.map τ) row.moved
  have size : 2+(r:ℂ)^2+t^2=3 := by exact_mod_cast three
  have norm : v*τ v= -6 := by
    simp only [v,map_sub,map_mul,map_intCast]
    linear_combination ((r:ℂ)^2+t^2)*R-(row.x*r+row.y*t)*J+2*H-2*size
  obtain ⟨T,_,tr,_⟩ := RankThree.quadratic_trace_norm_integers K pair vm vi
  have mass : (E:ℂ)=6+v^2 := by
    rw [←row.mass];dsimp only [v]
    linear_combination (row.x*r+row.y*t-2)*H-(row.x^2+row.y^2)*size
  have mem : (E:ℂ)∈K := mass ▸ K.add_mem (K.natCast_mem 6) (K.pow_mem vm 2)
  have other : τ (E:ℂ)=(e:ℂ) := by rw [←row.mass];simpa [map_ofNat] using row.conjugate
  have m' := congrArg τ mass
  simp only [other,map_add,map_ofNat,map_pow] at m'
  have trE : (E:ℂ)+e=(T:ℂ)^2+24 := by
    rw [mass,m',tr];linear_combination -2*norm
  have divide (n : ℤ) (np : (n:ℂ)≠0) (div : IsIntegral ℤ ((E:ℂ)/n)) : n ∣ T^2+24 := by
    obtain ⟨l,_,lt,_⟩ := RankThree.quadratic_trace_norm_integers K pair (K.div_mem mem (K.intCast_mem n)) div
    rw [map_div₀,other,map_intCast,←add_div] at lt
    have eq := (eq_div_iff np).mp lt
    refine ⟨l,?_⟩
    exact_mod_cast (show (T:ℂ)^2+24=n*l by linear_combination -trE-eq)
  have a := divide 2 (by norm_num) (by simpa using div2)
  have c := divide 3 (by norm_num) (by simpa using div3)
  have six : 6 ∣ T := by
    have h2 : 2∣T*T := by rw [←pow_two];omega
    have h3 : 3∣T*T := by rw [←pow_two];omega
    have two := (Int.prime_two.2.2 T T h2).elim id id
    have three := (Int.prime_three.2.2 T T h3).elim id id
    omega
  obtain ⟨j,tj⟩ := six
  let g := 2*(u:ℂ)-z
  have gm : g∈K := K.sub_mem (K.mul_mem (K.natCast_mem 2) um) (K.intCast_mem z)
  have gi : IsIntegral ℤ g := ((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul ui).sub (isIntegral_intCast z)
  have co : (u:ℂ)+(k:ℂ)/(u:ℂ)=z := by exact_mod_cast trace
  have anti : τ g= -g := by simp only [g,map_sub,map_mul,map_ofNat,map_intCast,uc];linear_combination 2*co
  have gs : g^2=(z:ℂ)^2-4*k := by
    field_simp [show (u:ℂ)≠0 by exact_mod_cast pos.ne'] at co
    dsimp [g];linear_combination 4*co
  let b := (2*v-T)*g
  have bm : b∈K := K.mul_mem (K.sub_mem (K.mul_mem (K.natCast_mem 2) vm) (K.intCast_mem T)) gm
  have bi : IsIntegral ℤ b := (((isIntegral_natCast (R:=ℤ) (B:=ℂ) 2).mul vi).sub (isIntegral_intCast T)).mul gi
  obtain ⟨B,_,scalar,_⟩ := RankThree.quadratic_trace_norm_integers K pair bm bi
  have fixed : τ b=b := by simp only [b,map_mul,map_sub,map_ofNat,map_intCast,anti];linear_combination 2*g*tr
  rw [fixed] at scalar
  have val : ((B/2:ℚ):ℂ)=b := by push_cast;linear_combination (1/2:ℂ)*scalar
  have br : IsIntegral ℤ (B/2:ℚ) := (isIntegral_algebraMap_iff (B:=ℂ)).mp (show IsIntegral ℤ ((B/2:ℚ):ℂ) by rwa [val])
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp br
  have mb : (m:ℂ)=b := by rw [←val];exact_mod_cast hm
  have s : (2*v-T)^2=(T:ℂ)^2+24 := by linear_combination -4*v*tr-4*norm
  refine ⟨j,m,?_⟩
  apply Int.cast_injective (α:=ℂ)
  push_cast
  rw [mb,show b^2=(2*v-T)^2*g^2 from mul_pow ..,gs,s,tj]
  push_cast
  ring

/-- In the paired codegree-two and codegree-three case, the two known
signed roots and the ordinary conjugate root already contribute enough to
the reciprocal-square moments to bound the categorical dimension. -/
theorem FixedQuadraticRow.three_cutoff {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {τ : ℂ ≃+* ℂ} (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {Q : FixedQuotient} {D E e u U V : ℝ} (row : FixedQuadraticRow Q K τ E e)
    {r t : ℤ} (χ : Q.Character (r:ℂ) (t:ℂ)) (three : 2+r^2+t^2=3)
    (div2 : IsIntegral ℤ ((E:ℂ)/2)) (div3 : IsIntegral ℤ ((E:ℂ)/3))
    {k : ℕ} {z : ℤ} (um : (u:ℂ)∈K) (ui : IsIntegral ℤ (u:ℂ))
    (uc : τ (u:ℂ)=(k:ℂ)/(u:ℂ)) (trace : u+k/u=z) (ep : 0<e) (order : e≤E)
    (kp : 0<k) (low : (k:ℝ)<u) (hi : u<e) (upper : u=k*D/E) (recip : 1/E+1/e=1/6)
    (ordinary : (u/e)^2≤U) (signed : (1/2)^2+(1/3)^2≤V)
    (budget : E*(U+V-1)≤1+Real.sqrt (3*(E-1))) : D<1000 := by
  by_contra! large
  have Ep := ep.trans_le order
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have up := (zero_lt_one.trans_le k1).trans low
  have compare : u*E=k*D := (eq_div_iff Ep.ne').mp upper
  have e12 : e≤12 := by
    by_contra! high
    linarith only [recip,one_div_le_one_div_of_le ep order,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<12) high]
  have E80 : 80<E := by
    nlinarith only [large,compare,mul_nonneg (sub_nonneg.mpr k1) (show 0≤D by linarith only [large]),
      mul_pos (sub_pos.mpr (hi.trans_le e12)) Ep]
  have e13 : e<13/2 := by
    by_contra! no
    linarith only [recip,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<80) E80,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13/2) no]
  obtain ⟨kr,zl,zh⟩ := quotient_trace_bounds kp low (hi.trans e13) trace
  have left : row.x≠r ∨ row.y≠t := by
    by_contra! eq
    have mv := row.moved
    simp [eq.1,eq.2] at mv
  have right : τ row.x≠r ∨ τ row.y≠t := by
    by_contra! eq
    exact left.elim (fun h => h (τ.injective (eq.1.trans (map_intCast τ r).symm)))
      (fun h => h (τ.injective (eq.2.trans (map_intCast τ t).symm)))
  obtain ⟨j,b,sq⟩ := trace_three_even_six pair row χ three left right div2 div3 um ui uc up trace
  obtain ⟨rfl,rfl⟩ := quotient_pair kp kr zl zh sq
  norm_num at compare trace low
  have E450 : 450<E := by
    nlinarith only [compare,large,mul_pos (sub_pos.mpr (hi.trans e13)) Ep]
  have e61 : e<61/10 := by
    by_contra! big
    linarith only [recip,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<450) E450,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<61/10) big]
  have u54 : 54/10<u := by
    have poly : u^2+3=6*u := by field_simp at trace;nlinarith only [trace]
    by_contra! no
    nlinarith only [poly,mul_nonneg (sub_nonneg.mpr low.le) (sub_nonneg.mpr no),no]
  have ratio : 7/8≤u/e := (le_div_iff₀ ep).mpr (by linarith only [u54,e61])
  have mass : 1/8≤U+V-1 := by
    nlinarith only [ordinary,signed,mul_nonneg (sub_nonneg.mpr ratio) (by linarith only [ratio] : 0≤u/e+7/8)]
  have small : Real.sqrt (3*(E-1))<E/8-1 := by
    have rad : 0≤3*(E-1) := by linarith only [E450]
    apply (Real.sqrt_lt rad (by linarith only [E450])).mpr
    nlinarith only [E450,mul_nonneg (sub_nonneg.mpr E450.le) Ep.le]
  linarith only [budget,small,mul_le_mul_of_nonneg_left mass Ep.le]

end CatLib.RankFour
