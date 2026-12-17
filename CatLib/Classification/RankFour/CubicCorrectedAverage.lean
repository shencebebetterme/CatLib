/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:07:19 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicCorrectedMoments
public import CatLib.NumberTheory.CubicTwistLifts
public import CatLib.NumberTheory.TwistPowerAverage

/-! # Galois averaging the corrected cubic induction trace -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

/-- The one rational row contributes one third to each of the three
conjugates. Dividing by two accounts for pairing the two signs. -/
def Parameters.CubicFrame.correctedRow {P : Parameters} {d : Fin 4→ℂ}
    (F : Parameters.CubicFrame P d) (j : Fin 4) : ℂ :=
  (d j/(∑ i,d i^2) + (F.r j:ℂ)/(3*∑ i,(F.r i:ℂ)^2))/2

/-- The corrected Frobenius columns are exactly the unit-coordinate
functional for every choice of the three cubic lifts. -/
theorem Parameters.CubicFrame.corrected_columns {P : Parameters} {d : Fin 4→ℂ}
    (F : Parameters.CubicFrame P d) (σ : Fin 3 ≃ (adjoin ℚ (Set.range d) →ₐ[ℚ] ℂ))
    (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : adjoin ℚ (Set.range d)),τ i x=σ i x)
    (j : Fin 4) : ∑ i,τ i (F.correctedRow j)=(if j=0 then (1:ℂ) else 0)/2 := by
  let K := adjoin ℚ (Set.range d)
  have sub (i) : d i∈K := subset_adjoin ℚ _ ⟨i,rfl⟩
  let x : K := ⟨d j/(∑ i,d i^2),K.div_mem (sub j) (K.toSubalgebra.sum_mem fun i _ => K.toSubalgebra.pow_mem (sub i) 2)⟩
  let := Fintype.ofEquiv (Fin 3) σ
  have changeLift : (∑ i,τ i (x:ℂ))=∑ i,F.τ i (x:ℂ) := by
    simp only [lift,F.lift_eq]
    exact (σ.sum_comp (fun φ => φ x)).trans (F.σ.sum_comp (fun φ => φ x)).symm
  change (∑ i,τ i (d j/(∑ i,d i^2)))=∑ i,F.τ i (d j/(∑ l,d l^2)) at changeLift
  simp only [correctedRow,map_div₀,map_add,map_ofNat,map_mul,map_sum,map_pow,map_intCast,←Finset.sum_div]
  simp only [map_div₀,map_sum,map_pow] at changeLift
  rw [Finset.sum_add_distrib,changeLift,show (∑ i,F.τ i (d j)/∑ k,F.τ i (d k)^2)=_ from
    (by simpa only [map_div₀,map_sum,map_pow] using F.embedding_sum j)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- Unsymmetrized corrected weight in the center. Its three conjugates
give the corrected real measure. -/
def cubicCorrectedWeight {P : Parameters} (F : Parameters.CubicFrame P (fun i => positiveLiftDimension sd (e i)))
    (B : SimpleClass (Center (Cover sd))) : ℂ :=
  (∑ i,(cubicRestriction sd e B i:ℂ)*F.correctedRow i)*cubicCentralDimension sd B

/-- For every squared-twist power whose indicator field is fixed, summing
the corrected twist trace over the three embeddings gives one. -/
theorem cubic_corrected_moment {P : Parameters} (F : Parameters.CubicFrame P (fun i => positiveLiftDimension sd (e i)))
    (hu : e 0=fusionUnitClass ℂ)
    (σ : Fin 3 ≃ (adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i))) →ₐ[ℚ] ℂ))
    (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ))
    (lift : ∀ i (x : adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))),τ i x=σ i x)
    (n : ℕ) (fix : ∀ i (x : indicatorValueField ℂ (2*n)),τ i x=x) :
    ∑ i,τ i (∑ B : SimpleClass (Center (Cover sd)),cubicCorrectedWeight sd e F B *
      centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) B^n)=1 := by
  change (∑ i,τ i (∑ B : SimpleClass (Center (Cover sd)),(∑ j,(cubicRestriction sd e B j:ℂ)*F.correctedRow j)*
      cubicCentralDimension sd B * _))=1
  rw [cubic_weighted_indicator]
  have fixed (i j) : τ i (cubicIndicatorDifference sd e n j)=cubicIndicatorDifference sd e n j := by
    apply fix i ⟨_,(indicatorValueField ℂ (2*n)).sub_mem
      (RankThree.normalizedInductionTrace_mem_indicatorField _ _ n _)
      (RankThree.normalizedInductionTrace_mem_indicatorField _ _ n _)⟩
  simp only [map_sum,map_mul,fixed]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,F.corrected_columns σ τ lift]
  simp [ite_div,ite_mul,cubicIndicatorDifference_unit sd e hu]

end CatLib.RankFour
