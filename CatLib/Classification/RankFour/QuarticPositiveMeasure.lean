/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:30:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticGaloisMeasure
public import CatLib.Classification.RankFour.QuarticTwistMass
public import CatLib.Classification.RankFour.QuarticField

/-! # The positive quartic twist measure and its two distinguished atoms -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- One positive measure realizes the alternating moments, has finite
root-of-unity support, and contains both forced atoms at their required weights. -/
theorem quartic_positive_twist_measure (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4)
    (ns : ¬AdmitsSphericalStructure C) :
    let u := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
    let v := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
    ∃ n : ℕ, ∃ w : Fin n × SimpleClass (Center (Cover sd)) → ℝ,
      ∃ z : Fin n × SimpleClass (Center (Cover sd)) → ℂ,
        (∀ x, 0 ≤ w x) ∧ (∀ x, IsOfFinOrder (z x)) ∧ (∑ x, w x) = 4 ∧
        2*u+v ≤ (∑ x, if z x=1 then w x else 0) ∧ v ≤ (∑ x, if z x = -1 then w x else 0) ∧
        ∀ k, 0 < k → signedDimensionField sd ⊓ indicatorValueField ℂ k = ⊥ →
          (∑ x, w x*(z x^k).re) = if Even k then 1 else 1/2 := by
  intro u v
  let rank := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  let : IsGalois ℚ (signedDimensionField sd) := (signed_quartic_field_abelian sd rank degree).1
  have full : Module.finrank ℚ (signedDimensionField sd)=4 := by
    rw [signedDimensionField_eq_perron sd (degree.trans rank.symm),degree]
  obtain ⟨n,w,z,hw,hz,mass,atoms,mom⟩ := positive_galois_twist_measure sd (full.trans rank.symm)
  rw [rank,Nat.cast_ofNat] at mass atoms
  refine ⟨n,w,z,hw,hz,mass,?_,?_,mom⟩
  · have h := atoms 1 ((2*u+v)/4) (fun σ => (quartic_twist_mass sd e degree ns σ).1)
    linarith only [h]
  · have h := atoms (-1) (v/4) (fun σ => (quartic_twist_mass sd e degree ns σ).2)
    linarith only [h]

end CatLib.RankFour
