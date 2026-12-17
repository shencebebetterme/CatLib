/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:23:30 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticOutside
public import CatLib.Classification.RankFour.QuarticRadicalEstimate
public import CatLib.Classification.RankFour.QuarticRadicalPairing
public import CatLib.Classification.RankFour.QuarticSignedOrder
public import CatLib.NumberTheory.BiquadraticTwoFive

/-! # The two quartic dimension cutoffs from the central moment budgets -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib SelfDualSphericalization IntermediateField QuarticBounds
open scoped IntermediateField Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯=4)
    (ns : ¬AdmitsSphericalStructure C)

include hu degree ns in
/-- The ordinary lower bound on the second moment converts the short
unsquared moment budget into the first row of Lemma 9.4. -/
theorem quartic_dimension_lt_of_short_budget (checked : Outside.CheckedThrough 41)
    (budget : 2*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re+
      (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re≤9/8) :
    fusionGlobalFPDim (C := C) ℂ<950 := by
  obtain ⟨A⟩ := exists_quartic_reciprocal_orbit sd e hu degree ns
  by_contra! high
  have small : A.p 0≤1/950 := A.identity ▸ one_div_le_one_div_of_le (by norm_num) high
  have sum := A.sump
  rw [Fin.sum_univ_four] at sum
  have lower : 13/40 < ∑ i,(A.p i)^2 := by
    rw [Fin.sum_univ_four]
    have c : (949/950:ℝ)^2≤(1-A.p 0)^2 := (sq_le_sq₀ (by norm_num) (by linarith only [small])).mpr
      (by linarith only [small])
    rw [show 1-A.p 0=A.p 1+A.p 2+A.p 3 by linarith only [sum]] at c
    nlinarith only [c,sq_nonneg (A.p 1-A.p 2),sq_nonneg (A.p 2-A.p 3),
      sq_nonneg (A.p 1-A.p 3),sq_nonneg (A.p 0)]
  have low := Outside.cutoff_of_oriented_orbit checked A.ρ A.transitive A.comm A.p A.q A.α
    A.pp A.qp A.sump A.sumq A.ratio A.strict A.least A.integral A.conjugates A.quotient A.h A.hp A.norm A.trace
    (by
      have sumBound : 2*(∑ i,(A.p i)^2)+(∑ i,(A.q i)^2)≤9/8 := by
        rw [A.ordinaryMoment,A.signedMoment]; exact budget
      linarith only [lower,sumBound])
  exact (not_lt_of_ge small) low

include e in
/-- Separating the four Perron conjugates computes the unit coefficient by the signed trace. -/
theorem columns_of_distinct_perron (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ))
    (dist : Function.Injective (fun i => τ i (fusionGlobalFPDim (C := C) ℂ:ℂ))) :
    ∀ j : SimpleClass C, ∑ i,τ i (positiveLiftDimension sd j/signedSquaredDimension sd)=
      if j=fusionUnitClass ℂ then 1 else 0 := by
  let K := signedDimensionField sd
  let ξ (i : SimpleClass C) := τ (e.symm i)
  have inj : Function.Injective (fun i => (ξ i) ∘ positiveLiftDimension sd) := by
    intro i j same
    have agree : (ξ i).toAlgHom.comp K.val=(ξ j).toAlgHom.comp K.val := adjoin_algHom_ext ℚ (by
      rintro _ ⟨l,rfl⟩; exact congrFun same l)
    exact e.symm.injective (dist (DFunLike.congr_fun agree ⟨_,perron_mem_signedDimensionField sd⟩))
  intro j
  have col := columns_of_separating sd ξ inj j
  exact (Equiv.sum_comp e.symm (fun i => τ i (_ / signedSquaredDimension sd))).symm.trans col

include hu degree ns in
/-- In the field ℚ(√2,√5), the periodic unsquared moment budget gives
the cutoff with no lattice-coordinate, norm, pairing, or ordering input. -/
theorem quartic_exceptional_dimension_lt_of_budget
    (field : signedDimensionField sd=adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)})
    (budget : 5*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re+
      4*(reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re≤15/4) :
    fusionGlobalFPDim (C := C) ℂ<950 := by
  classical
  let D := fusionGlobalFPDim (C := C) ℂ
  let K := signedDimensionField sd
  obtain ⟨A⟩ := exists_quartic_reciprocal_orbit sd e hu degree ns
  have dm : (D:ℂ)∈K := perron_mem_signedDimensionField sd
  have pairs := Biquadratic.second_embedding_pairs K field D dm A.τ A.idτ A.dist A.ρ A.move A.transitive A.comm
  have pair := signed_order_pairing sd A.τ A.γ A.p A.q A.pp A.qp (columns_of_distinct_perron sd e A.τ A.dist)
    A.perron A.signed (fun i => pairs i ⟨D,dm⟩) (fun i => pairs i ⟨_,A.signed_mem⟩)
  have a (i) : A.α i=A.p i/A.q i := (eq_div_iff (A.qp i).ne').mpr (A.ratio i).symm
  have integer : IsIntegral ℤ (∑ i,(A.α i:ℂ)) := IsIntegral.sum _ (fun i _ => A.integral i)
  obtain ⟨t,tr⟩ := integer_of_fixed_complex integer (by
    intro σ; rw [map_sum]; simp only [A.conjugates]; exact Equiv.sum_comp (A.ρ σ) (fun i => (A.α i:ℂ)))
  have traceT : (t:ℝ)=∑ i,A.α i := by exact_mod_cast tr
  have sumRatio : (t:ℝ)=∑ i,A.p i/A.q i := by simpa only [←a] using traceT
  have product : (∏ i,A.p i)= (A.h:ℝ)^2*(∏ i,A.q i) := by
    simp only [A.ratio,Finset.prod_mul_distrib,A.norm]
  have hn : (1:ℝ)≤A.h := by exact_mod_cast A.hp
  have prod : ∏ i,A.q i≤∏ i,A.p i := by
    rw [product]; exact le_mul_of_one_le_left (Finset.prod_nonneg (fun i _ => (A.qp i).le)) (one_le_pow₀ hn)
  have sumBound : 5*(∑ i,(A.p i)^2)+4*(∑ i,(A.q i)^2)≤15/4 := by
    rw [A.ordinaryMoment,A.signedMoment]; exact budget
  by_contra! high
  have small : A.p 0≤1/950 := A.identity ▸ one_div_le_one_div_of_le (by norm_num) high
  obtain ⟨r,_,tmax⟩ := fixed_trace_bounds (A.p 0) (A.p 1) (A.p 2) (A.p 3) (A.q 0) (A.q 1) (A.q 2) (A.q 3) t (A.pp 0) (A.pp 1) (A.pp 2) (A.pp 3)
    small A.strict.le (A.least 1) (A.second 1) (A.second 2) (by simpa [Fin.sum_univ_four,add_assoc] using A.sump)
    (by simpa [Fin.sum_univ_four,add_assoc] using A.sumq) (by simpa [Fin.prod_univ_four] using prod)
    (by simpa only [Fin.sum_univ_four,squareSum] using sumBound)
    (by simpa only [Fin.sum_univ_four] using A.trace) pair (by simpa only [Fin.sum_univ_four] using sumRatio)
  have two : (Real.sqrt 2:ℂ)∈K := by
    change _∈signedDimensionField sd; rw [field]; exact subset_adjoin ℚ _ (Set.mem_insert ..)
  have five : (Real.sqrt 5:ℂ)∈K := by
    change _∈signedDimensionField sd; rw [field]; exact subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have correction := Biquadratic.correction_of_orbit D (field ▸ dm) A.τ A.idτ A.dist A.ρ
    (fun σ i => (A.move σ i ⟨_,two⟩).symm) (fun σ i => (A.move σ i ⟨_,five⟩).symm)
    A.α A.integral A.conjugates A.quotient (fun i => a i ▸ div_pos (A.pp i) (A.qp i))
    (by rw [a,div_lt_one (A.qp 0)]; exact A.strict)
    (by rw [←traceT]; exact_mod_cast tmax) A.h A.hp A.norm
  exact (not_lt_of_ge small) (quartic_cutoff_of_conjugate_estimate A.p A.q A.α A.sump A.sumq A.ratio
    (Or.inr ⟨sumBound,r,correction⟩))

include hu degree ns in
/-- Theorem 9.1 from the two unsquared central moment bounds of §3.
The square-twist bound for fields omitting √2 is already categorical. -/
theorem quartic_dimension_lt_of_moments (checked : Outside.CheckedThrough 41)
    (short : (Real.sqrt 5:ℂ) ∉ signedDimensionField sd →
      2*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re+
        (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re≤9/8)
    (periodic : signedDimensionField sd=adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)} →
      5*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re+
        4*(reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re≤15/4) :
    fusionGlobalFPDim (C := C) ℂ<950 := by
  by_cases two : (Real.sqrt 2:ℂ)∈signedDimensionField sd
  · by_cases five : (Real.sqrt 5:ℂ)∈signedDimensionField sd
    · have rank : Fintype.card (SimpleClass C)=4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
      let := (signedDimensionField_finite sd).1
      have d : Module.finrank ℚ (signedDimensionField sd)=4 := by
        rw [signedDimensionField_eq_perron sd (degree.trans rank.symm)]; exact degree
      have eq := biquadratic_of_contains_sqrt_two_five _ d two five
      exact quartic_exceptional_dimension_lt_of_budget sd e hu degree ns eq (periodic eq)
    · exact quartic_dimension_lt_of_short_budget sd e hu degree ns checked (short five)
  · exact quartic_dimension_lt_of_check checked sd e hu degree ns two

end CatLib.RankFour
