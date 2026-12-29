/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticWeightedMoments
public import CatLib.LinearAlgebra.DeterminantFour
public import CatLib.LinearAlgebra.PowerMoments

/-! # Exact trace determinants for the quartic profiles in §3.5

The moment Gram determinant equals the squared Vandermonde determinant
times the product of its weights. We compute both the index square and
the second power sum of the weights with this one determinant identity.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles
abbrev RatioPolynomial := CatLib.RankFour.QuarticBounds.Outside.Coefficients
open CatLib.RankFour.QuarticDescent
open scoped Matrix

/-- The first seven power sums with weights having prescribed first four
moments. The quartic recurrence gives the remaining three moments. -/
def moments {R : Type*} [Ring R] (P : RatioPolynomial) (u v w z : R) : Fin 7 → R :=
  let s := P.t*z-P.s*w+P.k*v-P.h*u
  let t := P.t*s-P.s*z+P.k*w-P.h*v
  let r := P.t*t-P.s*s+P.k*z-P.h*w
  ![u,v,w,z,s,t,r]

/-- Hankel matrix of a moment sequence through degree six. -/
def gram {R : Type*} (v : Fin 7 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => v ⟨i.val+j.val, by omega⟩

def ordinary (P : RatioPolynomial) : Matrix (Fin 4) (Fin 4) ℤ :=
  gram (moments P 4 P.t (P.t^2-2*P.s) (P.t^3-3*P.t*P.s+3*P.k))

def weighted (P : RatioPolynomial) (m₂ m₃ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  gram (moments P 1 1 m₂ m₃)

/-- The exact rational value of Tr(q²), by adding the determinants at ±1
to cancel the odd elementary symmetric functions. -/
def traceSq (P : RatioPolynomial) (m₂ m₃ : ℤ) : ℚ :=
  let G := ordinary P
  let M := weighted P m₂ m₃
  3 + ((2*det4 M-det4 (G+M)-det4 (G-M):ℤ):ℚ)/(det4 G:ℤ)

theorem poly_roots (P : RatioPolynomial) (x : Fin 4 → ℝ) (r : P.roots (x 0) (x 1) (x 2) (x 3)) (y : ℝ) :
    poly P y = (y-x 0)*(y-x 1)*(y-x 2)*(y-x 3) := by
  obtain ⟨a,b,c,d⟩ := r
  simp only [poly,a,b,c,d]
  ring

private abbrev μ (x q : Fin 4 → ℝ) := CatLib.powerMoment x q

private theorem recurrence (P : RatioPolynomial) (x q : Fin 4 → ℝ)
    (roots : ∀ i, poly P (x i)=0) (n : ℕ) :
    μ x q (n+4)=P.t*μ x q (n+3)-P.s*μ x q (n+2)+P.k*μ x q (n+1)-P.h*μ x q n := by
  simp only [μ,CatLib.powerMoment,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [poly] at roots
  simp only [pow_add,pow_one]
  linear_combination q i*(x i)^n*(roots i)

private def form (x q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.vandermonde x)ᵀ * Matrix.diagonal q * Matrix.vandermonde x

private theorem gram_eq_form (P : RatioPolynomial) (x q : Fin 4 → ℝ) (rs : ∀ i, poly P (x i)=0) :
    gram (moments P (μ x q 0) (μ x q 1) (μ x q 2) (μ x q 3)) = form x q := by
  have four := recurrence P x q rs 0
  have five := recurrence P x q rs 1
  have six := recurrence P x q rs 2
  have seq : ∀ j : Fin 7, moments P (μ x q 0) (μ x q 1) (μ x q 2) (μ x q 3) j=μ x q j := by
    intro j
    fin_cases j <;> simp [moments,←four,←five,←six,Matrix.cons_val]
  calc
    _ = Matrix.of (fun i j : Fin 4 => μ x q (i.val + j.val)) := by
      ext i j
      exact seq ⟨i.val + j.val, by omega⟩
    _ = form x q := CatLib.powerMoment_matrix x q

private theorem form_det (x q : Fin 4 → ℝ) :
    (form x q).det=(Matrix.vandermonde x).det^2 * ∏ i,q i := by
  unfold form
  rw [← CatLib.powerMoment_matrix]
  exact CatLib.det_powerMoment_matrix x q

private def cast (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Int.castRingHom ℝ).mapMatrix M

private theorem cast_moments (P : RatioPolynomial) (u v w z : ℤ) :
    cast (gram (moments P u v w z)) = gram (moments P (u:ℝ) v w z) := by
  ext i j
  change ((moments P u v w z ⟨i.val+j.val,by omega⟩ : ℤ):ℝ)=moments P (u:ℝ) v w z ⟨i.val+j.val,by omega⟩
  generalize (⟨i.val+j.val,by omega⟩:Fin 7)=k
  fin_cases k <;> simp [moments,Matrix.cons_val]

private theorem cast_det (M : Matrix (Fin 4) (Fin 4) ℤ) : ((det4 M:ℤ):ℝ)=(cast M).det := by
  rw [det4_eq_det]; exact RingHom.map_det (Int.castRingHom ℝ) M

private theorem form_equalities (P : RatioPolynomial) (x q : Fin 4 → ℝ)
    (r : P.roots (x 0) (x 1) (x 2) (x 3))
    (m₂ m₃ : ℤ) (mass : ∑ i,q i=1) (m₁ : ∑ i,q i*x i=1)
    (sec : ∑ i,q i*x i^2=(m₂:ℝ)) (third : ∑ i,q i*x i^3=(m₃:ℝ)) :
    cast (ordinary P)=form x (fun _ => 1) ∧ cast (weighted P m₂ m₃)=form x q := by
  have rs (i : Fin 4) : poly P (x i)=0 := by
    rw [poly_roots P x r]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> simp
  have ord : cast (ordinary P)=form x (fun _ => 1) := by
    rw [ordinary,cast_moments,←gram_eq_form P x _ rs]
    congr 2
    all_goals obtain ⟨a,b,c,_d⟩ := r
    all_goals simp [μ,CatLib.powerMoment,Fin.sum_univ_four,a,b,c]
    all_goals ring
  have wt : cast (weighted P m₂ m₃)=form x q := by
    rw [weighted,cast_moments,←gram_eq_form P x _ rs]
    simp [μ,CatLib.powerMoment,mass,m₁,sec,third]
  exact ⟨ord,wt⟩

/-- The ordinary discriminant and the weighted index-square expression
in terms of the power basis and the reciprocal codegrees. -/
theorem determinants (P : RatioPolynomial) (x q : Fin 4 → ℝ)
    (r : P.roots (x 0) (x 1) (x 2) (x 3))
    (m₂ m₃ : ℤ) (mass : ∑ i,q i=1) (m₁ : ∑ i,q i*x i=1)
    (sec : ∑ i,q i*x i^2=(m₂:ℝ)) (third : ∑ i,q i*x i^3=(m₃:ℝ)) :
    ((det4 (ordinary P):ℤ):ℝ)=(Matrix.vandermonde x).det^2 ∧
    ((det4 (weighted P m₂ m₃):ℤ):ℝ)=(Matrix.vandermonde x).det^2*∏ i,q i := by
  obtain ⟨ord,wt⟩ := form_equalities P x q r m₂ m₃ mass m₁ sec third
  simp only [cast_det,ord,wt,form_det,Finset.prod_const_one,mul_one,and_self]

/-- The Gram and determinant tests compute the squared sum of the actual
four reciprocal weights, at the real embedding of the rational result. -/
theorem traceSq_eq (P : RatioPolynomial) (x q : Fin 4 → ℝ)
    (r : P.roots (x 0) (x 1) (x 2) (x 3)) (distinct : Function.Injective x)
    (m₂ m₃ : ℤ) (mass : ∑ i,q i=1) (m₁ : ∑ i,q i*x i=1)
    (sec : ∑ i,q i*x i^2=(m₂:ℝ)) (third : ∑ i,q i*x i^3=(m₃:ℝ)) :
    (traceSq P m₂ m₃:ℝ)=∑ i,(q i)^2 := by
  obtain ⟨ord,wt⟩ := form_equalities P x q r m₂ m₃ mass m₁ sec third
  have add : cast (ordinary P + weighted P m₂ m₃)=form x (fun i => 1+q i) := by
    change (Int.castRingHom ℝ).mapMatrix _=_
    rw [map_add]; change cast _+cast _=_
    rw [ord,wt,form,form,form,←Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]
  have sub : cast (ordinary P - weighted P m₂ m₃)=form x (fun i => 1-q i) := by
    change (Int.castRingHom ℝ).mapMatrix _=_
    rw [map_sub]; change cast _-cast _=_
    rw [ord,wt,form,form,form,←Matrix.diagonal_sub,Matrix.mul_sub,Matrix.sub_mul]
  have det := Matrix.det_vandermonde_ne_zero_iff.mpr distinct
  unfold traceSq
  push_cast
  simp only [cast_det,ord,wt,add,sub,form_det,Finset.prod_const_one,mul_one]
  field_simp [det]
  simp only [Fin.prod_univ_four,Fin.sum_univ_four] at mass ⊢
  linear_combination -(q 0+q 1+q 2+q 3+1)*mass

end CatLib.RankFour.QuarticProfiles
