/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:07:43 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic

/-! # The discriminant divisor of a real quadratic Dirichlet character

A primitive even quadratic Gauss sum squares to its conductor. The two
integral Gauss periods give its discriminant modulo four. These facts
identify the discriminant divisor of a quadratic field cut out at any
cyclotomic level.
-/
@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open ZMod AddChar DirichletCharacter
open scoped ZMod Classical
variable {N : ℕ} [NeZero N]

/-- Fourier inversion on a primitive even quadratic character computes its
Gauss sum squared, including at composite conductor. -/
theorem even_gauss_sum_sq (χ : DirichletCharacter ℂ N) (primitive : χ.IsPrimitive)
    (quad : χ.IsQuadratic) (even : χ.Even) :
    gaussSum χ stdAddChar ^ 2=(N:ℂ) := by
  let g := gaussSum χ stdAddChar
  have first : 𝓕 (χ : ZMod N → ℂ)=g • (χ : ZMod N → ℂ) := by
    funext j
    rw [primitive.fourierTransform_eq_inv_mul_gaussSum,quad.inv,even.eval_neg]
    exact mul_comm .. 
  have twice := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) 1
  rw [first,_root_.map_smul,first] at twice
  have sign : χ (-1)=1 := even
  simpa [g,Pi.smul_apply,pow_two,sign] using twice

/-- Once the image of the standard primitive root is fixed, the same unit
acts on every value of the additive character. -/
theorem stdAddChar_action {σ : ℂ ≃ₐ[ℚ] ℂ} {u : (ZMod N)ˣ}
    (root : σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N)) (j : ZMod N) :
    σ (stdAddChar j)=stdAddChar ((u:ZMod N)*j) := by
  have h (t : ZMod N) : stdAddChar (t*j)=stdAddChar t^j.val := by
    rw [←map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  rw [←one_mul j,h,map_pow,root,one_mul,h]

private theorem integral_additive (j : ZMod N) : IsIntegral ℤ (stdAddChar j) := by
  have order : stdAddChar j^N=1 := by rw [←map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero_eq_one]
  exact (order ▸ (isIntegral_one : IsIntegral ℤ (1:ℂ)) : IsIntegral ℤ (stdAddChar j^N)).of_pow (Nat.pos_of_ne_zero (NeZero.ne N))

omit [NeZero N] in
private theorem eval_fixed {χ : DirichletCharacter ℂ N} (quad : χ.IsQuadratic)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (i : ZMod N) : σ (χ i)=χ i := by
  rcases quad i with h|h|h <;> simp [h]

private theorem integral_gauss {χ : DirichletCharacter ℂ N} (quad : χ.IsQuadratic) :
    IsIntegral ℤ (gaussSum χ stdAddChar) := IsIntegral.sum _ fun j _ => by
  rcases quad j with h|h|h <;> simp [h,integral_additive,isIntegral_zero]

private theorem gauss_action {χ : DirichletCharacter ℂ N} (quad : χ.IsQuadratic)
    {σ : ℂ ≃ₐ[ℚ] ℂ} {u : (ZMod N)ˣ} (root : σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N)) :
    σ (gaussSum χ stdAddChar)=χ u * gaussSum χ stdAddChar := by
  calc
    _ = gaussSum χ (stdAddChar.mulShift (u:ZMod N)) := by
      simp only [gaussSum,map_sum,map_mul,eval_fixed quad,stdAddChar_action root,mulShift_apply]
    _ = _ := by rw [gaussSum_mulShift_eq,quad.inv]

omit [NeZero N] in
private theorem square_one {χ : DirichletCharacter ℂ N} (quad : χ.IsQuadratic) (u : (ZMod N)ˣ) :
    χ u^2=1 := by
  rcases quad u with zero|one|neg
  · exact False.elim (((Units.isUnit u).map χ).ne_zero zero)
  all_goals simp [*]

/-- The level of a primitive even quadratic character with the same Galois
action as √m is a square multiple of m and is zero or one modulo four. -/
theorem primitive_quadratic_level {m : ℕ} (sf : Squarefree m)
    (χ : DirichletCharacter ℂ N) (primitive : χ.IsPrimitive) (quad : χ.IsQuadratic) (even : χ.Even)
    (action : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ u : (ZMod N)ˣ, σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N) ∧
      σ (Real.sqrt m:ℂ)=χ u*(Real.sqrt m:ℂ)) :
    (∃ k : ℤ,(N:ℤ)=m*k^2) ∧ ((N:ℤ)%4=0 ∨ (N:ℤ)%4=1) := by
  let r : ℂ := Real.sqrt m
  let g := gaussSum χ stdAddChar
  have rs : r^2=(m:ℂ) := by dsimp [r];exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
  have gs : g^2=(N:ℂ) := even_gauss_sum_sq χ primitive quad even
  have ri : IsIntegral ℤ r := (rs ▸ (isIntegral_natCast m) : IsIntegral ℤ (r^2)).of_pow (by decide : 0<2)
  obtain ⟨b,val⟩ := integer_of_fixed_complex ((integral_gauss quad).mul ri) (fun σ => by
    obtain ⟨u,root,rad⟩ := action σ
    change σ r=χ u*r at rad
    rw [map_mul,gauss_action quad root,rad]
    linear_combination gaussSum χ stdAddChar*r*square_one quad u)
  have sq : b^2=(m:ℤ)*N := by
    exact_mod_cast (show (b:ℂ)^2=(m:ℂ)*N by rw [val,mul_pow,rs,show gaussSum χ stdAddChar^2=(N:ℂ) from gs,mul_comm])
  obtain ⟨k,hk⟩ := ((Int.squarefree_natCast.mpr sf).dvd_pow_iff_dvd two_ne_zero).mp (show (m:ℤ)∣b^2 from ⟨N,sq⟩)
  have mn : (m:ℤ)≠0 := by exact_mod_cast sf.ne_zero
  have level : (N:ℤ)=m*k^2 := by
    apply mul_left_cancel₀ mn
    rw [←sq,hk];ring
  refine ⟨⟨k,level⟩,?_⟩
  let P := ∑ j : ZMod N,if χ j=1 then stdAddChar j else 0
  let M := ∑ j : ZMod N,if χ j= -1 then stdAddChar j else 0
  have intP : IsIntegral ℤ P := IsIntegral.sum _ fun j _ => by split <;> first | exact integral_additive j | exact isIntegral_zero
  have intM : IsIntegral ℤ M := IsIntegral.sum _ fun j _ => by split <;> first | exact integral_additive j | exact isIntegral_zero
  have sum : P+M=gaussSum (χ^2) stdAddChar := by
    unfold P M gaussSum
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rcases quad j with h|h|h <;> norm_num [h,MulChar.pow_apply' _ two_ne_zero]
  have diff : P-M=g := by
    unfold P M g gaussSum;rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rcases quad j with h|h|h <;> norm_num [h]
  have sqQuad : (χ^2).IsQuadratic := by
    intro j
    rcases quad j with h|h|h <;> norm_num [MulChar.pow_apply' _ two_ne_zero,h]
  obtain ⟨t,ht⟩ := integer_of_fixed_complex (intP.add intM) (fun σ => by
    obtain ⟨u,root,_⟩ := action σ
    rw [sum,gauss_action sqQuad root,MulChar.pow_apply_coe,square_one quad,one_mul])
  have relation : 4*(P*M)=(t:ℂ)^2-N := by
    rw [ht,←gs,←diff];ring
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (intP.mul intM) (fun σ => by
    apply mul_left_cancel₀ (by norm_num : (4:ℂ)≠0)
    calc 4*σ (P*M)=σ (4*(P*M)) := by rw [map_mul σ 4 (P*M),map_ofNat]
         _=_ := by rw [relation];simp)
  have delta : (N:ℤ)=t^2-4*n := by exact_mod_cast (show (N:ℂ)=(t:ℂ)^2-4*n by rw [hn];linear_combination relation)
  have rem : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rw [delta]
  have mod : (t^2-4*n)%4=((t%4)*(t%4))%4 := by
    rw [Int.sub_emod,Int.mul_emod 4 n,pow_two,Int.mul_emod t t];simp
  rw [mod]
  rcases rem with h|h|h|h <;> rw [h] <;> decide

/-- Compatibility with a power automorphism descends along a divisor of the
cyclotomic level, by expressing a primitive c-th root as a power of an
N-th root. -/
theorem restrict_root_action {c : ℕ} [NeZero c] (d : c∣N)
    {σ : ℂ ≃ₐ[ℚ] ℂ} {u : (ZMod N)ˣ}
    (root : σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N)) :
    σ (stdAddChar (1:ZMod c))=stdAddChar (ZMod.unitsMap d u:ZMod c) := by
  obtain ⟨b,eq⟩ := d
  have bp : (b:ℂ)≠0 := by
    have bn : b≠0 := by rintro rfl;rw [mul_zero] at eq;exact (NeZero.ne N) eq
    exact_mod_cast bn
  have cp : (c:ℂ)≠0 := by exact_mod_cast NeZero.ne c
  have changeRoot (j : ℤ) : stdAddChar (j:ZMod c)=stdAddChar ((b:ZMod N)*(j:ZMod N)) := by
    rw [←Int.cast_natCast b,←Int.cast_mul,stdAddChar_coe,stdAddChar_coe]
    congr 1
    rw [show (N:ℂ)=c*b by exact_mod_cast eq]
    push_cast
    field_simp [bp,cp]
  have pow := changeRoot 1
  simp only [Int.cast_one,mul_one] at pow
  rw [pow,stdAddChar_action root]
  let a := (u:ZMod N).val
  have coeN : (a:ZMod N)=(u:ZMod N) := ZMod.natCast_zmod_val _
  have coeC : (ZMod.unitsMap (show c∣N from ⟨b,eq⟩) u:ZMod c)=(a:ZMod c) := by
    change ZMod.castHom (show c∣N from ⟨b,eq⟩) (ZMod c) (u:ZMod N)=_
    rw [←coeN,map_natCast]
  rw [coeC]
  have hc := changeRoot (a:ℤ)
  simp only [Int.cast_natCast] at hc
  rw [hc,coeN,mul_comm]

/-- The primitive character at the conductor has the same quadratic
Galois action on the radical as the original character. -/
theorem quadratic_conductor_arithmetic {m : ℕ} (sf : Squarefree m)
    (χ : DirichletCharacter ℂ N) (quad : χ.IsQuadratic) (even : χ.Even)
    (action : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ u : (ZMod N)ˣ, σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N) ∧
      σ (Real.sqrt m:ℂ)=χ u*(Real.sqrt m:ℂ)) :
    (∃ k : ℤ,(χ.conductor:ℤ)=m*k^2) ∧ ((χ.conductor:ℤ)%4=0 ∨ (χ.conductor:ℤ)%4=1) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have values (u : (ZMod N)ˣ) : χ u=ψ (ZMod.unitsMap χ.conductor_dvd_level u) := by
    have v := congrArg (fun χ' : DirichletCharacter ℂ N => χ'.toUnitHom u) χ.changeLevel_primitiveCharacter
    rw [changeLevel_toUnitHom] at v
    exact congrArg Units.val v.symm
  have quad' : ψ.IsQuadratic := by
    intro a
    by_cases ha : IsUnit a
    · obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective χ.conductor_dvd_level u
      rw [←values];exact quad v
    · exact Or.inl (ψ.map_nonunit ha)
  have even' : ψ.Even := by
    have neg : ZMod.unitsMap χ.conductor_dvd_level (-1)= -1 := by ext;simp [ZMod.unitsMap]
    have v := values (-1)
    rw [neg] at v
    exact v.symm.trans even
  apply primitive_quadratic_level sf ψ χ.primitiveCharacter_isPrimitive quad' even'
  intro σ
  obtain ⟨u,root,rad⟩ := action σ
  exact ⟨_,restrict_root_action χ.conductor_dvd_level root,by rw [←values];exact rad⟩

/-- The positive fundamental discriminant attached to a squarefree radicand. -/
def fundamentalDiscriminant (m : ℕ) : ℕ := if m%4=1 then m else 4*m

/-- A real quadratic character cutting out `ℚ(√m)` has conductor equal to
the fundamental discriminant times an integral square. -/
theorem conductor_eq_fundamentalDiscriminant_mul_sq {m : ℕ} (sf : Squarefree m)
    (χ : DirichletCharacter ℂ N) (quad : χ.IsQuadratic) (even : χ.Even)
    (action : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ u : (ZMod N)ˣ,
      σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N) ∧ σ (Real.sqrt m:ℂ)=χ u*(Real.sqrt m:ℂ)) :
    ∃ k : ℤ,(χ.conductor:ℤ)=fundamentalDiscriminant m * k^2 := by
  obtain ⟨⟨k,hk⟩,mod4⟩ := quadratic_conductor_arithmetic sf χ quad even action
  have sqfree : ¬4∣m := fun h => (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) h
  unfold fundamentalDiscriminant
  split_ifs with odd
  · exact ⟨k,hk⟩
  · have ke : k%2=0 := by
      by_contra ne
      have rem : k%4=1 ∨ k%4=3 := by omega
      have residues : k^2%4=1 := by
        rw [pow_two,Int.mul_emod]; rcases rem with h|h <;> rw [h] <;> decide
      rw [hk,Int.mul_emod,residues,mul_one,Int.emod_emod] at mod4
      omega
    refine ⟨k/2,?_⟩
    rw [hk]; push_cast
    have eq : k=2*(k/2) := by omega
    linear_combination (m:ℤ)*(k+2*(k/2))*eq

end CatLib.QuadraticCharacter
