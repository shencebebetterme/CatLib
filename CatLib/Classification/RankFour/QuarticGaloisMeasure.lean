module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticUnsquaredMoments
public import CatLib.NumberTheory.FiniteGaloisAverage
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # One Galois-averaged measure for all applicable unsquared twist orders -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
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
The factor four scales the probability measure to the normalization of §3. -/
theorem quartic_galois_measure (rank : Fintype.card (SimpleClass C) = 4) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let w := centerWeight p
    let z := twistScalar ℂ r
    ∃ m : ℕ, 0 < m ∧ ∃ γ : Fin m → (ℂ ≃ₐ[ℚ] ℂ), ∀ n : ℕ,
      (∃ τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ),
        (∀ j, ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
          if j=fusionUnitClass ℂ then 1 else 0) ∧
        (∀ i x, x ∈ indicatorValueField ℂ n → τ i x=x)) →
      (4 / (m : ℂ)) * (∑ i, ∑ b, γ i (w b) * γ i (z b)^n) = if Even n then 1 else 1/2 := by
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
  rw [rank,Nat.cast_ofNat] at avg
  simp only [x,map_sum,map_mul,map_pow] at avg
  rw [← value]
  have nonzero : (m : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp
  linear_combination avg

/-- The measure of §3 works simultaneously for every positive order where
the signed dimension field has trivial intersection with the indicator field. -/
theorem quartic_measure_of_disjoint (rank : Fintype.card (SimpleClass C) = 4)
    (full : Module.finrank ℚ (signedDimensionField sd) = 4) [IsGalois ℚ (signedDimensionField sd)] :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∃ m : ℕ, 0 < m ∧ ∃ γ : Fin m → (ℂ ≃ₐ[ℚ] ℂ), ∀ n : ℕ, 0 < n →
      signedDimensionField sd ⊓ indicatorValueField ℂ n = ⊥ →
      (4 / (m : ℂ)) * (∑ i, ∑ b, γ i (centerWeight p b) * γ i (twistScalar ℂ r b)^n) =
        if Even n then 1 else 1/2 := by
  intro p r
  obtain ⟨m,pos,γ,mom⟩ := quartic_galois_measure sd rank
  obtain ⟨σ,col⟩ := full_degree_columns sd (full.trans rank.symm)
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (full ▸ by decide)
  refine ⟨m,pos,γ,fun n hn dis => mom n ?_⟩
  let J := indicatorValueField ℂ n
  let : FiniteDimensional ℚ J := FiniteDimensional.of_finrank_pos ((indicatorValueField_degree hn).symm ▸ Nat.totient_pos.mpr hn)
  choose τ hK hJ using fun i => complex_automorphism_fixing_disjoint K J dis (σ i)
  refine ⟨τ,fun j => ?_,hJ⟩
  have dim (i) : positiveLiftDimension sd i ∈ K := subset_adjoin ℚ _ ⟨i,rfl⟩
  have E : signedSquaredDimension sd ∈ K := K.sum_mem (fun i _ => K.toSubalgebra.pow_mem (dim i) 2)
  simpa only [fun i => hK i _ (K.div_mem (dim j) E)] using col j

end CatLib.RankFour
