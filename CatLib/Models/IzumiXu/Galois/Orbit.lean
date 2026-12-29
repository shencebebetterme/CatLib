/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:11:53 +08:00
-/
module

public import CatLib.Models.IzumiXu.Galois.Gauge
public import CatLib.Models.IzumiXu.Galois.Four
public import CatLib.Classification.Invariant
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # The tensor classes in each Izumi–Xu Galois orbit

The mixed associator and the exceptional loop are complete invariants
within the family obtained by field automorphisms. This computes the
orbit without assuming that every category on the row lies in it.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open FusionMultiplicity.Rules
variable {s : Branch} {σ τ : ℂ ≃+* ℂ}

private theorem change_basis (A : (rules s).Recoupling ℂ) (u : (rules s).VertexGauge ℂ) :
    IsTensorEquivalent ℂ A.Space (u • A).Space :=
  (isTensorEquivalent_iff ℂ _ _).mpr
    ⟨VertexGauge.equivalence u A,inferInstance,Functor.additive_of_preserves_binary_products _,
      inferInstance⟩

private theorem equal_systems (A B : (rules s).Recoupling ℂ) (h : A = B) :
    IsTensorEquivalent ℂ A.Space B.Space := by
  subst B
  exact ⟨𝟭 _,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

theorem tensor_iff :
    IsTensorEquivalent ℂ (Space s σ) (Space s τ) ↔ parameter s σ = parameter s τ := by
  constructor
  · intro h
    exact Prod.ext (necessary h).1 (necessary h).2
  intro h
  rcases radical_choice h with a|a
  · exact equal_systems _ _ (coefficients_eq h a)
  have swap : IsTensorEquivalent ℂ
      ((permutation s).gauge ℂ • coefficients s σ).Space
      ((rules s).scalarGauge sign • coefficients s τ).Space :=
    (isTensorEquivalent_iff ℂ _ _).mpr
      ⟨(invert s).equivalence (preserves h a),inferInstance,
        Functor.additive_of_preserves_binary_products _,inferInstance⟩
  exact (change_basis (coefficients s σ) ((permutation s).gauge ℂ)).trans
    (swap.trans (change_basis (coefficients s τ) ((rules s).scalarGauge sign)).symm)

variable (s)

def orbitRel : Setoid (ℂ ≃+* ℂ) := tensorFamilySetoid ℂ (Space s)

theorem orbit_classification : ClassifiedBy (orbitRel s) (parameter s) (Allowed s) where
  exists_iff p := ⟨exists_parameter s p,by rintro ⟨σ,rfl⟩; exact allowed s σ⟩
  equiv_iff σ τ := (tensorFamilySetoid_iff ℂ (Space s) σ τ).trans tensor_iff

theorem orbit_card : Nat.card (Quotient (orbitRel s)) = 4 := by
  rw [Nat.card_congr (orbit_classification s).classesEquiv,Nat.card_congr (choices s).symm]
  simp

theorem normal_form (σ : ℂ ≃+* ℂ) :
    ∃! b : Bool × Bool, IsTensorEquivalent ℂ (Space s σ) (Space s (automorphism s b)) := by
  obtain ⟨b,p⟩ := (choices s).surjective ⟨parameter s σ,allowed s σ⟩
  have e := tensor_iff.mpr ((parameter_choice s b).trans (congrArg Subtype.val p)).symm
  exact ⟨b,e,fun c h => (chosen_iff s c b).mp (h.symm.trans e)⟩

end CatLib.IzumiXu.Galois
