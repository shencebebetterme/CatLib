/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:22:15 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Recognition
public import CatLib.FusionCategory.NearGroup.VacuumInvariant

/-! # A direct test for equivalence of rigid C₃ near-group symbols -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open TensorCategory

/-- The generator's mixed associator and the inverse vacuum, in the
order used for the explicit Galois models. -/
def invariant (R : Solution s) : ℂ × ℂ :=
  ((shape s).gXg R 1 1, ((shape s).cross R 0 0)⁻¹)

variable {s} (R : Solution s) [RigidCategory R.Space]

theorem invariant_of_model {σ : ℂ ≃+* ℂ} (h : IsTensorEquivalent ℂ R.Space (Galois.Space s σ)) :
    invariant s R = Galois.parameter s σ := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp h
  let : RigidCategory (Galois.coefficients s σ).Space :=
    inferInstanceAs (RigidCategory (Galois.Space s σ))
  obtain ⟨α,p⟩ := (shape s).bicharacter_equiv (shape s)
    (A := R) (B := Galois.coefficients s σ) E
  have n : α 1 ≠ 0 := by rw [← map_zero α]; exact α.injective.ne (by decide)
  refine Prod.ext ((p 1 1).trans (Galois.mixed s σ _ n)) ?_
  have q := (shape s).vacuum_equiv (shape s) (A := R) (B := Galois.coefficients s σ) E
  exact (congrArg Inv.inv q).trans (inverse_vacuum s σ)

theorem invariant_allowed : Galois.Allowed s (invariant s R) := by
  obtain ⟨σ,h⟩ := recoupling_model s R
  rw [invariant_of_model R h]
  exact Galois.allowed s σ

theorem model_iff (σ : ℂ ≃+* ℂ) :
    IsTensorEquivalent ℂ R.Space (Galois.Space s σ) ↔
      invariant s R = Galois.parameter s σ := by
  refine ⟨invariant_of_model R,fun e => ?_⟩
  obtain ⟨τ,h⟩ := recoupling_model s R
  exact h.trans (Galois.tensor_iff.mpr ((invariant_of_model R h).symm.trans e))

/-- Both scalars are intrinsic to the unmarked tensor class. -/
theorem equivalent_iff (Q : Solution s) [RigidCategory Q.Space] :
    IsTensorEquivalent ℂ R.Space Q.Space ↔ invariant s R = invariant s Q := by
  obtain ⟨σ,h⟩ := recoupling_model s Q
  rw [invariant_of_model Q h,← model_iff]
  exact ⟨fun g => g.trans h,fun g => g.trans h.symm⟩

end CatLib.IzumiXu.Classification
