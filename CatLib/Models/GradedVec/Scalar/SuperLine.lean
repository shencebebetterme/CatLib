/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.GradedVec.Scalar.Simples
public import CatLib.Models.GradedVec.Scalar.SuperModels

@[expose] public section
/-! # The odd line of the pointed model of super vector spaces -/

universe u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory groupCohomology

namespace VecG

variable (k : Type u) [CommRing k]

/-- The braiding of the odd line of the model of super vector spaces with itself is `-𝟙`. -/
theorem braiding_single_sVec :
    (β_ (single k (AbelianThreeCocycle.associator (sVecCocycle k)) (Multiplicative.ofAdd 1))
      (single k (AbelianThreeCocycle.associator (sVecCocycle k)) (Multiplicative.ofAdd 1))).hom =
      -𝟙 _ := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  rw [mat_neg_apply]
  refine (mat_braiding_hom_swap (ζ := sVecCocycle k)
    (single k (AbelianThreeCocycle.associator (sVecCocycle k)) (Multiplicative.ofAdd 1))
    (single k (AbelianThreeCocycle.associator (sVecCocycle k)) (Multiplicative.ofAdd 1))
    PUnit.unit PUnit.unit).trans ?_
  rw [sVecCocycle_braid]
  have h : zsign k ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))) *
      (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)))) = -1 := zsign_one k
  refine (congrArg Units.val h).trans ?_
  rw [Units.val_neg, Units.val_one]
  exact (congrArg Neg.neg (mat_id_apply_self _ _)).symm

end VecG

end CatLib.TensorCategory
