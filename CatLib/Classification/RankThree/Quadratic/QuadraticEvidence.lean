/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticCodegrees
public import CatLib.Classification.RankThree.Quadratic.QuadraticPairs

/-! # Codegree pairs attached to the signed and unsigned character -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open Matrix IntermediateField
open scoped Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
variable {k l m n : ℤ} {a : Fin 3 → ℂ}

theorem SignedCharacter.map_ring (ha : SignedCharacter k l m n a) (τ : ℂ ≃+* ℂ) :
    SignedCharacter k l m n (τ∘a) :=
  ⟨by simpa using congrArg τ ha.unit,by simpa using congrArg τ ha.xx,
    by simpa using congrArg τ ha.yy,by simpa using congrArg τ ha.xy⟩

/-- Every complex character of a signed self-dual rank-three table has real
coordinates and strictly positive codegree. -/
theorem SignedCharacter.positive_codegree (ha : SignedCharacter k l m n a) :
    0 < (a ⬝ᵥ a).re ∧ (a ⬝ᵥ a).im=0 := by
  let c : ℂ ≃+* ℂ := starRingAut
  have eq : a = c∘a := by
    by_contra! ne
    have hc := ha.map_ring c
    have orth := Parameters.rankThreeCharacter_orthogonal ha.unit ha.xx ha.yy ha.xy hc.unit hc.xx hc.yy hc.xy ne
    have zero := congrArg Complex.re orth
    change (∑ i, a i * conj (a i)).re = _ at zero
    simp only [Complex.mul_conj,Fin.sum_univ_three,ha.unit,Complex.normSq_one,Complex.add_re,
      Complex.ofReal_re,Complex.zero_re] at zero
    linarith only [zero,Complex.normSq_nonneg (a 1),Complex.normSq_nonneg (a 2)]
  have dot : a ⬝ᵥ a = ((∑ i, Complex.normSq (a i) : ℝ) : ℂ) := by
    conv_lhs => arg 2; rw [eq]
    simp only [dotProduct,Function.comp_apply,c,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.mul_conj _
  rw [dot]
  refine ⟨?_,rfl⟩
  simp only [Complex.ofReal_re,Fin.sum_univ_three,ha.unit,Complex.normSq_one]
  linarith only [Complex.normSq_nonneg (a 1),Complex.normSq_nonneg (a 2)]

/-- The coordinates of every quadratic character give a positive real pair
and a rational character with integer coordinates. -/
theorem SignedCharacter.codegree_pair (ha : SignedCharacter k l m n a)
    (assoc : k^2+l^2=k*n+l*m+1) (τ : ℂ ≃+* ℂ) (moved : τ∘a ≠ a)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (values : ∀ i, a i ∈ L)
    (pair : ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z:ℂ)*τ z)
    (d : ℂ) (eq : d=a ⬝ᵥ a)
    (pos : 0<d.re ∧ d.im=0) (pos' : 0<(τ d).re ∧ (τ d).im=0) :
    ∃ P : CodegreePair, P.x=d.re ∧ P.y=(τ d).re ∧ (P.b:ℂ)=d*τ d ∧
      P.a+P.g=7+3*k^2+3*l^2+m^2+n^2 ∧
      ∃ x y : ℤ, P.g=1+x^2+y^2 ∧ SignedCharacter k l m n ![1,(x:ℂ),(y:ℂ)] := by
  have dn : a ⬝ᵥ a ≠ 0 := by rw [←eq];intro zero;simp [zero] at pos
  obtain ⟨x,y,char,gp,recip,sum⟩ := ha.quadratic_codegrees assoc τ moved dn L values pair
  let g : ℤ := 1+x^2+y^2
  have di : IsIntegral ℤ d := by
    rw [eq,dotProduct,Fin.sum_univ_three]
    exact (((ha.coordinate_integral 0).mul (ha.coordinate_integral 0)).add
      ((ha.coordinate_integral 1).mul (ha.coordinate_integral 1))).add
      ((ha.coordinate_integral 2).mul (ha.coordinate_integral 2))
  have mem : d ∈ L := eq ▸ L.sum_mem (fun i _ => L.mul_mem (values i) (values i))
  obtain ⟨t,b,tr,no⟩ := quadratic_trace_norm_integers L pair mem di
  change (a ⬝ᵥ a)⁻¹ + (τ (a ⬝ᵥ a))⁻¹ + (g:ℂ)⁻¹ = 1 at recip
  rw [←eq] at recip sum
  let P := CodegreePair.ofComplex t b g gp pos pos' tr no recip
  have tot : t+g=7+3*k^2+3*l^2+m^2+n^2 := by
    change d+τ d+(g:ℂ)=_ at sum
    rw [←tr] at sum
    exact_mod_cast sum
  exact ⟨P,rfl,rfl,no,tot,x,y,rfl,char⟩

/-- The integer character of a quadratic presentation with nonzero mixed
coefficients is nonzero at both nonunit labels, hence its codegree exceeds two. -/
theorem integer_codegree_gt_two {k l m n x y : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : SignedCharacter k l m n ![1,(x:ℂ),(y:ℂ)]) : 2<1+x^2+y^2 := by
  have xy : x*y=k*x+l*y := by exact_mod_cast (show (x:ℂ)*y=k*x+l*y from h.xy)
  have xx : x^2=1+m*x+k*y := by exact_mod_cast (show (x:ℂ)^2=1+m*x+k*y from h.xx)
  have nx : x ≠ 0 := by
    intro e
    simp only [e,zero_mul,mul_zero,zero_add] at xy
    have ny := (mul_eq_zero.mp xy.symm).resolve_left hl
    simp [e,ny] at xx
  have ny : y ≠ 0 := by intro e; simp [e,hk,nx] at xy
  have p := sq_pos_of_ne_zero nx
  have q := sq_pos_of_ne_zero ny
  omega

theorem signed_trace_gt_nine {k l m n : ℤ} (assoc : k^2+l^2=k*n+l*m+1) :
    9 < 7+3*k^2+3*l^2+m^2+n^2 := by
  have nz : k≠0 ∨ l≠0 := by by_contra! z;simp [z.1,z.2] at assoc
  have p := sq_nonneg k; have q := sq_nonneg l
  have r := sq_nonneg m; have s := sq_nonneg n
  rcases nz with h|h <;> have := sq_pos_of_ne_zero h <;> omega

end CatLib.RankThree
