/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:51:14 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.TwistPowerMoments
public import CatLib.NumberTheory.FiniteGaloisAverage
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # One Galois-averaged measure for all applicable unsquared twist orders -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical Polynomial
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- A common list of embeddings averages the unsquared twists in every order.
The lifts fixing indicator values can be chosen separately for each order.
The rank scales the probability measure when the signed character conjugates fill the table. -/
theorem galois_twist_measure :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let w := centerWeight p
    let z := twistScalar ℂ r
    ∃ m : ℕ, 0 < m ∧ ∃ γ : Fin m → (ℂ ≃ₐ[ℚ] ℂ), ∀ n : ℕ,
      (∃ τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ),
        (∀ j, ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
          if j=fusionUnitClass ℂ then 1 else 0) ∧
        (∀ i x, x ∈ indicatorValueField ℂ n → τ i x=x)) →
      ((Fintype.card (SimpleClass C) : ℂ) / (m : ℂ)) * (∑ i, ∑ b, γ i (w b) * γ i (z b)^n) = if Even n then 1 else 1/2 := by
  classical
  intro p r w z
  let B := SimpleClass (Center (Cover sd))
  let a : B ⊕ B → ℂ := Sum.elim w z
  let A := algebraicClosure ℚ ℂ
  have dim (X : Cover sd) : pivotalDimension ℂ p X ∈ A :=
    mem_algebraicClosure_iff'.mpr ((pivotalDimension_isIntegral ℂ p X).tower_top (A := ℚ))
  have integral (j) : IsIntegral ℚ (a j) := by
    cases j with
    | inl b =>
      exact mem_algebraicClosure_iff'.mp (A.toSubalgebra.pow_mem
        (A.div_mem (dim b.rep.1) (A.sum_mem (fun i _ => A.toSubalgebra.pow_mem (dim i.rep) 2))) 2)
    | inr b =>
      obtain ⟨k,hk,root⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
      refine ⟨Polynomial.X^k-Polynomial.C 1,Polynomial.monic_X_pow_sub_C 1 hk.ne',?_⟩
      simpa [a,z] using (sub_eq_zero.mpr root : twistScalar ℂ r b ^ k - 1 = 0)
  obtain ⟨m,pos,γ,orbit⟩ := finite_galois_average a integral
  refine ⟨m,pos,γ,fun n ⟨τ,col,fixed⟩ => ?_⟩
  let L := adjoin ℚ (Set.range a)
  let x := ∑ b, w b * z b^n
  have mem : x ∈ L := L.sum_mem fun b _ =>
    L.mul_mem (subset_adjoin ℚ _ ⟨Sum.inl b,rfl⟩) (L.toSubalgebra.pow_mem (subset_adjoin ℚ _ ⟨Sum.inr b,rfl⟩) n)
  let v : ℚ := if Even n then 1 else 1/2
  have value : (v : ℂ) = if Even n then 1 else 1/2 := by by_cases h : Even n <;> simp [v,h]
  have avg := galois_average_of_sum γ τ x v (fun j => by
    obtain ⟨π,h⟩ := orbit (τ j)
    exact ⟨π,fun i => h i x mem⟩) ((unsquared_moment_of_fixed_indicators sd n τ col fixed).trans value.symm)
  simp only [x,map_sum,map_mul,map_pow] at avg
  rw [← value]
  have nonzero : (m : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp
  linear_combination avg

/-- The measure of §3 works simultaneously for every positive order where
the signed dimension field has trivial intersection with the indicator field. -/
theorem galois_twist_measure_of_disjoint
    (full : Module.finrank ℚ (signedDimensionField sd) = Fintype.card (SimpleClass C)) [IsGalois ℚ (signedDimensionField sd)] :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∃ m : ℕ, 0 < m ∧ ∃ γ : Fin m → (ℂ ≃ₐ[ℚ] ℂ), ∀ n : ℕ, 0 < n →
      signedDimensionField sd ⊓ indicatorValueField ℂ n = ⊥ →
      ((Fintype.card (SimpleClass C) : ℂ) / (m : ℂ)) * (∑ i, ∑ b, γ i (centerWeight p b) * γ i (twistScalar ℂ r b)^n) =
        if Even n then 1 else 1/2 := by
  intro p r
  obtain ⟨m,pos,γ,mom⟩ := galois_twist_measure sd
  obtain ⟨σ,col⟩ := full_degree_columns sd full
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  refine ⟨m,pos,γ,fun n hn dis => mom n ?_⟩
  let J := indicatorValueField ℂ n
  let : FiniteDimensional ℚ J := FiniteDimensional.of_finrank_pos ((indicatorValueField_degree hn).symm ▸ Nat.totient_pos.mpr hn)
  choose τ hK hJ using fun i => complex_automorphism_fixing_disjoint K J dis (σ i)
  refine ⟨τ,fun j => ?_,hJ⟩
  have dim (i) : positiveLiftDimension sd i ∈ K := subset_adjoin ℚ _ ⟨i,rfl⟩
  have E : signedSquaredDimension sd ∈ K := K.sum_mem (fun i _ => K.toSubalgebra.pow_mem (dim i) 2)
  simpa only [fun i => hK i _ (K.div_mem (dim j) E)] using col j

/-- Every full-degree Galois signed field gives a positive finite measure
of mass equal to the rank. Its alternating moments hold simultaneously
at disjoint orders and every uniform atom lower bound survives averaging. -/
theorem positive_galois_twist_measure (full : Module.finrank ℚ (signedDimensionField sd) = Fintype.card (SimpleClass C))
    [IsGalois ℚ (signedDimensionField sd)] :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∃ n : ℕ, ∃ w : Fin n × SimpleClass (Center (Cover sd)) → ℝ,
      ∃ z : Fin n × SimpleClass (Center (Cover sd)) → ℂ,
        (∀ x, 0 ≤ w x) ∧ (∀ x, IsOfFinOrder (z x)) ∧ (∑ x, w x) = Fintype.card (SimpleClass C) ∧
        (∀ d : ℂ, ∀ t : ℝ, (∀ σ : ℂ ≃ₐ[ℚ] ℂ,
          t ≤ ∑ b, if σ (twistScalar ℂ r b)=d then (σ (centerWeight p b)).re else 0) →
          (Fintype.card (SimpleClass C):ℝ)*t ≤ ∑ x, if z x=d then w x else 0) ∧
        ∀ k, 0 < k → signedDimensionField sd ⊓ indicatorValueField ℂ k = ⊥ →
          (∑ x, w x*(z x^k).re) = if Even k then 1 else 1/2 := by
  dsimp only
  obtain ⟨n,hn,γ,mom⟩ := galois_twist_measure_of_disjoint sd full
  let p := coverPivotal sd
  let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
  let rank : ℝ := Fintype.card (SimpleClass C)
  let factor := rank/(n : ℝ)
  let B := SimpleClass (Center (Cover sd))
  let W (i : Fin n) (b : B) := (γ i (centerWeight p b)).re
  let Z (i : Fin n) (b : B) := γ i (twistScalar ℂ r b)
  let w (x : Fin n × B) := factor * W x.1 x.2
  let z (x : Fin n × B) := Z x.1 x.2
  obtain ⟨mass,nonneg,_⟩ := centerMeasure_properties p (coverPivotal_spherical sd)
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have scale : factor*(n:ℝ)=rank := div_mul_cancel₀ _ pos.ne'
  have posScale : 0 ≤ factor := div_nonneg (Nat.cast_nonneg _) pos.le
  have atom (d : ℂ) (t : ℝ) (condition : ∀ i, t ≤ ∑ b, if Z i b=d then W i b else 0) :
      rank*t ≤ ∑ x, if z x=d then w x else 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => condition i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    calc
      rank*t = factor*((n : ℝ)*t) := by rw [←mul_assoc,scale]
      _ ≤ _ := mul_le_mul_of_nonneg_left h posScale
      _ = _ := by
        simp only [z,w,Fintype.sum_prod_type,Finset.mul_sum,mul_ite,mul_zero]
  refine ⟨n,w,z,fun x => mul_nonneg posScale (nonneg _ _).1,fun x => ?_,?_,?_,fun k hk dis => ?_⟩
  · obtain ⟨k,hk,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r x.2 (Vafa.simpleTwist_isOfFinOrder ℂ r x.2))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by
      change (γ x.1 (twistScalar ℂ r x.2))^k = 1
      rw [←map_pow,eq,map_one]⟩
  · simp only [w,W,Fintype.sum_prod_type,← Finset.mul_sum,← Complex.re_sum,← map_sum,mass,map_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Complex.natCast_re,scale]
    rfl
  · intro d t ht
    exact atom d t (fun i => ht (γ i))
  · have h := congrArg Complex.re (mom k hk dis)
    have coef : ((factor : ℝ) : ℂ) = (Fintype.card (SimpleClass C):ℂ)/(n:ℂ) := by simp [factor,rank]
    rw [←coef,Complex.re_ofReal_mul] at h
    change factor * (∑ i, ∑ b, γ i (centerWeight p b) * γ i (twistScalar ℂ r b)^k).re =
      (if Even k then (1:ℂ) else 1/2).re at h
    simp only [Complex.re_sum,Complex.mul_re,fun i b => (nonneg (γ i) b).2,zero_mul,sub_zero] at h
    simp only [w,z,W,Z,Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum]
    simpa only [apply_ite Complex.re,Complex.one_re,Complex.div_ofNat_re] using h

end CatLib.SelfDualSphericalization
