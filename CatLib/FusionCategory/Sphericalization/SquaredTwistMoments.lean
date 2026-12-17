/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:39:55 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.DimensionField
public import CatLib.FusionCategory.Sphericalization.SignedCharacters
public import CatLib.FusionCategory.Sphericalization.SignTwistMoments
public import CatLib.FusionCategory.Indicators.EvenInductionTrace
public import CatLib.LinearAlgebra.CharacterAverages
public import CatLib.NumberTheory.DimensionEmbeddings
public import CatLib.NumberTheory.SmallCyclotomic

/-! # The first three squared-twist moments in the full-degree case

An embedding sends the signed dimension row to another character row. Their
weighted column sums vanish off the unit. The real parts of the even indicators
of orders two, four and six are fixed, so the same embeddings compute all
three real moments of the squared center twists.
-/

@[expose] public section
noncomputable section

namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
open SelfDualSphericalization Matrix
open scoped Matrix ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C)

open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

theorem columns_of_separating (τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ))
    (distinct : Function.Injective (fun i => (τ i) ∘ positiveLiftDimension sd)) :
    ∀ j : SimpleClass C, ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
      if j = fusionUnitClass ℂ then 1 else 0 := by
  classical
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let a := positiveLiftDimension sd
  let R : Matrix (SimpleClass C) (SimpleClass C) ℂ := fun i j => τ i (a j)
  have prod (v i j) : R v i * R v j = ∑ k, (signedCoefficient sd i j k : ℂ) * R v k := by
    simpa [R,a] using congrArg (τ v) (positiveLiftDimension_mul sd i j)
  have orth (i j) (ne : i ≠ j) : R i ⬝ᵥ R j = 0 :=
    symmetric_table_characters_orthogonal (fun i j k => (signedCoefficient sd i j k : ℂ))
      (fun i j k => congrArg Int.cast (signedCoefficient_swap_last sd i j k))
      (prod i) (prod j) (fun eq => ne (distinct eq))
  have nonzero := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
  rw [cover_dimension_eq_twice] at nonzero
  have nz := right_ne_zero_of_mul nonzero
  intro j
  have h := character_weighted_columns (fusionUnitClass ℂ) R
    (fun i => by simp [R,a,positiveLiftDimension_unit]) (fun i => τ i (signedSquaredDimension sd))
    (fun i => by simp [R,a,dotProduct,signedSquaredDimension,pow_two])
    (fun i => (map_ne_zero _).mpr nz) orth j
  simpa only [map_div₀,R,a] using h

theorem full_degree_columns (degree : Module.finrank ℚ (signedDimensionField sd) =
    Fintype.card (SimpleClass C)) :
    ∃ τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ), ∀ j : SimpleClass C,
      ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
        if j = fusionUnitClass ℂ then 1 else 0 := by
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  obtain ⟨τ,distinct⟩ := separating_complex_automorphisms (positiveLiftDimension sd) degree
  exact ⟨τ,columns_of_separating sd τ distinct⟩

variable [Fintype (SimpleClass (Cover sd))]
  [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

def evenLiftIndicatorDifference (r : ℕ) (j : SimpleClass C) : ℂ :=
  let v := normalizedInductionTrace (coverPivotal sd) (coverPivotal_spherical sd) r
  v ((simpleClasses sd) (false,j)) - v ((simpleClasses sd) (true,j))

omit [Fintype (SimpleClass C)] in
theorem evenLiftIndicatorDifference_unit (r : ℕ) : evenLiftIndicatorDifference sd r (fusionUnitClass ℂ) = 2 := by
  let u := fusionUnitClass (C := C) ℂ
  have iso := signedObjectIso sd false u ≪≫ positiveUnitIso sd
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  have eq : (simpleClasses sd) (false,u) = fusionUnitClass ℂ := by
    change _ = SimpleClass.of (𝟙_ (Cover sd))
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨iso⟩
  dsimp only [evenLiftIndicatorDifference]
  rw [show (simpleClasses sd) (false,fusionUnitClass ℂ) = _ from eq,
    normalizedInductionTrace_unit,normalizedInductionTrace_sign]
  norm_num

theorem even_moment (r : ℕ) :
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    ∑ b, centerWeight p b * centerTwistSquare p h b ^ r =
      (∑ j, (positiveLiftDimension sd j / signedSquaredDimension sd) * evenLiftIndicatorDifference sd r j) / 2 := by
  intro p h
  rw [centerWeight_twistPower, ← (simpleClasses sd).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [p,dimension_signed_simple, Bool.false_eq_true,ite_false,ite_true,
    cover_dimension_eq_twice,evenLiftIndicatorDifference,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem even_moment_of_fixed_real_parts (τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ))
    (col : ∀ j : SimpleClass C, ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
      if j = fusionUnitClass ℂ then 1 else 0) (r : ℕ)
    (invariant : ∀ i (z : ℂ), z ∈ indicatorValueField ℂ (2*r) → (τ i z).re = z.re) :
    (∑ i, τ i (∑ b, centerWeight (coverPivotal sd) b *
      centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b ^ r)).re = 1 := by
  classical
  let a := positiveLiftDimension sd
  let E := signedSquaredDimension sd
  have realA (i j) : conj (τ i (a j)) = τ i (a j) := by
    have eq : pivotalDimension ℂ (coverPivotal sd) (positive sd j) = a j := coverPivotal_dimension sd _
    rw [← eq]
    exact sphericalDimension_galois_real _ (coverPivotal_spherical sd) _ _
  have realE (i) : conj (τ i E) = τ i E := by
    simp only [E,signedSquaredDimension,map_sum,map_pow]
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (realA i j)
  have realRatio (i j) : (τ i (a j / E)).im = 0 := Complex.conj_eq_iff_im.mp (by
    simp only [map_div₀,realA,realE])
  let v := evenLiftIndicatorDifference sd r
  have fixed (i j) : (τ i (v j)).re = (v j).re :=
    invariant i _ ((indicatorValueField ℂ (2*r)).sub_mem
      (normalizedInductionTrace_mem_indicatorField _ _ r _)
      (normalizedInductionTrace_mem_indicatorField _ _ r _))
  let A (j) := a j/E
  have mass (j) : ∑ i, (τ i (A j)).re = if j = fusionUnitClass ℂ then 1 else 0 := by
    rw [← Complex.re_sum,col]
    split <;> rfl
  have term (j) : ∑ i, (τ i (A j) * τ i (v j)).re =
      (if j = fusionUnitClass ℂ then 1 else 0) * (v j).re := by
    simp only [Complex.mul_re,show ∀ i, (τ i (A j)).im = 0 from fun i => realRatio i j,
      zero_mul,sub_zero,fixed,← Finset.sum_mul,mass]
  rw [even_moment]
  change (∑ i, τ i ((∑ j, A j * v j)/2)).re = 1
  simp only [map_div₀,map_ofNat,map_sum,map_mul,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [Complex.div_ofNat_re,Complex.re_sum,term]
  simp [ite_mul,v,evenLiftIndicatorDifference_unit]

/-- If the signed field has degree equal to the rank, one family of lifts
gives moment one in each of orders one, two and three after squaring twists. -/
theorem full_degree_squared_twist_moments (degree : Module.finrank ℚ (signedDimensionField sd) =
    Fintype.card (SimpleClass C)) :
    ∃ τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ), ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
      (∑ i, τ i (∑ b, centerWeight (coverPivotal sd) b *
        centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b ^ r)).re = 1 := by
  obtain ⟨τ,col⟩ := full_degree_columns sd degree
  refine ⟨τ,fun r lo hi => even_moment_of_fixed_real_parts sd τ col r ?_⟩
  exact fun i _ hz => indicator_realPart_fixed (by omega) (τ i) hz

/-- When √2 is absent from the signed field the same choice of embeddings
also gives the fourth squared-twist moment. -/
theorem four_squared_twist_moments (degree : Module.finrank ℚ (signedDimensionField sd) =
    Fintype.card (SimpleClass C)) (outside : (Real.sqrt 2 : ℂ) ∉ signedDimensionField sd) :
    ∃ τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ), ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      (∑ i, τ i (∑ b, centerWeight (coverPivotal sd) b *
        centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b ^ r)).re = 1 := by
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  have sq : (Real.sqrt 2 : ℂ)^2 = ((2 : ℚ) : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨τ,distinct,fix⟩ := separating_automorphisms_fixing_quadratic
    (positiveLiftDimension sd) degree _ 2 sq outside
  refine ⟨τ,fun r lo hi => even_moment_of_fixed_real_parts sd τ (columns_of_separating sd τ distinct) r ?_⟩
  intro i z hz
  by_cases four : r = 4
  · subst r
    exact indicator_realPart_fixed_eight (τ i) (fix i) hz
  · exact indicator_realPart_fixed (by omega) (τ i) hz

end CatLib.SelfDualSphericalization
