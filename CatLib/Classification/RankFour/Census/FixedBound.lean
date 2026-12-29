/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:07:30 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.PerronBound

/-! # The sign character bounds the fixed-involution search

A formal codegree of two accounts for half the reciprocal mass. If
a spherical conjugate has large codegree, the remaining two rows give
a lower bound on the reciprocal second moment. The second indicator
estimate then gives a uniform bound of 177.
-/

@[expose] public section
namespace CatLib.RankFour.Census
open CategoryTheory SelfDualSphericalization FusionCenter Polynomial
attribute [local instance] centerRigid

private theorem two_rows_bound {D x y : ℝ} (pos : 0 < D)
    (sum : 2⁻¹ + D⁻¹ + x + y = 1)
    (upper : (9 * ((2⁻¹ : ℝ)^2 + D⁻¹^2 + x^2 + y^2) - 31/10) * D ≤ 44) :
    D < 177 := by
  have lower : 3/8 - D⁻¹/2 ≤ (2⁻¹ : ℝ)^2 + D⁻¹^2 + x^2 + y^2 := by
    nlinarith only [congrArg (fun r : ℝ => (r-2⁻¹-D⁻¹)^2) sum,
      sq_nonneg (x-y),sq_nonneg (D⁻¹)]
  linarith only [upper,mul_le_mul_of_nonneg_right lower pos.le,inv_mul_cancel₀ pos.ne']

private theorem frame_bound {P : Parameters} {v : Fin 4 → ℝ} (R : P.RealCharacterFrame v)
    (two : R.degree 0 = 2) {D : ℝ} (root : (tensorCasimirPolynomial P.tensor).eval (D:ℂ) = 0)
    (upper : (9 * (reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re - 31/10)
      * D ≤ 44) : D < 177 := by
  rw [R.casimir_polynomial,eval_prod] at root
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp root
  have eq : D = R.degree i := by
    apply Complex.ofReal_injective
    exact sub_eq_zero.mp (by simpa using hi)
  have sum := R.column_pair 0 0
  simp only [fun a => (R.character a).1,one_mul,one_div,ite_true,Fin.sum_univ_four,two] at sum
  rw [R.casimir_polynomial,reciprocalSquareMoment_roots _
    (fun a => by exact_mod_cast (R.degree_pos a).ne')] at upper
  simp only [← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,
    Fin.sum_univ_four,two,eq] at upper
  rw [eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · change R.degree 0 < 177
    rw [two]; norm_num
  · exact two_rows_bound (R.degree_pos 1) sum upper
  · exact two_rows_bound (x := (R.degree 1)⁻¹) (y := (R.degree 3)⁻¹) (R.degree_pos 2)
      (by linarith only [sum]) (by convert upper using 1; ring)
  · exact two_rows_bound (x := (R.degree 1)⁻¹) (y := (R.degree 2)⁻¹) (R.degree_pos 3)
      (by linarith only [sum]) (by convert upper using 1; ring)

/-- The fixed-involution family, with the invertible simple in position one. -/
def fixedParameters (a b c d : ℕ) : Parameters := ⟨0,0,0,1,0,1,a,b,c,d⟩

/-- In a self-dual table with a fixed involution, the character
`[1,-1,0,0]` forces every conjugate of the spherical dimension below 177. -/
theorem fixed_dimension_bound {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {a b c d : ℕ} (ht : Parameters.read (ordinaryTensor e) =
      fixedParameters a b c d) :
    (σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2)).re < 177 := by
  let P := Parameters.read (ordinaryTensor e)
  let v : Fin 4 → ℝ := ![1,-1,0,0]
  have hv : P.IsCharacter v := by
    unfold P
    rw [ht]
    refine ⟨rfl,fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [v,fixedParameters,Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val]
  obtain ⟨R⟩ := P.exists_realCharacterFrame
    (by unfold P;rw [read_ordinaryTensor sd e hu]; exact ordinaryTensor_associative e) v hv
  have two : R.degree 0 = 2 := by
    norm_num [Parameters.RealCharacterFrame.degree,R.first,v,Fin.sum_univ_four,Matrix.cons_val]
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (CategoryTheory.Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center C))
  obtain ⟨root,_,_,upper⟩ := spherical_conjugate_constraints sd e hu p hs σ
  apply frame_bound R two _ upper
  have real : ((σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2)).re : ℂ) =
      σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) := by
    apply Complex.conj_eq_iff_re.mp
    simp only [map_sum,map_pow,sphericalDimension_galois_real p hs σ]
  rw [real]
  exact root

end CatLib.RankFour.Census
