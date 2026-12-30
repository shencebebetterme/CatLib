/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:04:41 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Classes
public import CatLib.Models.IzumiXu.Galois.Permutation
public import CatLib.FusionCategory.FusionMultiplicity.GaloisTensor
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Scalar symmetry of the two four-class Izumi–Xu families -/

@[expose] public section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (s : Branch)

/-- The scalar and coefficient constructions yield equivalent tensor categories. -/
theorem scalar_comparison (σ : ℂ ≃+* ℂ) :
    IsTensorEquivalent ℂ ((realization s).conjugate σ).C (Galois.Space s σ) :=
  FusionMultiplicity.Rules.Recoupling.conjugate_equivalent σ (recoupling s)

theorem conjugate_iff (σ τ : ℂ ≃+* ℂ) :
    IsTensorEquivalent ℂ ((realization s).conjugate σ).C ((realization s).conjugate τ).C ↔
      Galois.parameter s σ = Galois.parameter s τ := by
  refine Iff.trans ?_ Galois.tensor_iff
  exact ⟨fun h => ((scalar_comparison s σ).symm.trans h).trans (scalar_comparison s τ),
    fun h => ((scalar_comparison s σ).trans h).trans (scalar_comparison s τ).symm⟩

/-- Arbitrary realizations, with independent object and Hom universes,
are related by exactly one of the four selected scalar conjugations. -/
theorem unique_scalar (P : Realization ℂ (row s).table_laws) (Q : Realization ℂ (row s).table_laws) :
    ∃! b, IsTensorEquivalent ℂ (P.conjugate (Galois.automorphism s b)).C Q.C := by
  obtain ⟨b,p,_⟩ := exists_unique s P.labels P.table_eq
  obtain ⟨c,q,_⟩ := exists_unique s Q.labels Q.table_eq
  exact Galois.unique_conjugation s _ (conjugate_iff s)
    ((scalar_comparison s _).trans p) ((scalar_comparison s _).trans q)

open Galois

theorem tensorClasses_onTensor (σ : ℂ ≃+* ℂ) (x : Quotient (tensorRel s)) :
    tensorClasses s (Realization.onTensor σ x) =
      Galois.translate (coordinate s σ) (tensorClasses s x) := by
  refine tensor_permutation s _ (tensorClasses s) (conjugate_iff s) ?_ σ x
  intro P
  exact (scalar_comparison s _).trans
    ((Realization.tensorSetoid_iff _ _).mp (tensor_realization s P).choose_spec.1)

theorem unique_embedding (x y : Quotient (tensorRel s)) :
    ∃! b, Realization.onTensor (automorphism s b) x = y :=
  unique_move s (tensorClasses s) (A := Realization.onTensor) (tensorClasses_onTensor s) x y

theorem fixed_class_iff (σ : ℂ ≃+* ℂ) (x : Quotient (tensorRel s)) :
    Realization.onTensor σ x = x ↔ σ omega = omega ∧ σ (d s) = d s :=
  fixes_iff s (tensorClasses s) (A := Realization.onTensor) (tensorClasses_onTensor s) σ x

theorem scalar_image_card :
    Nat.card (Set.range (Realization.scalarAction.{1,0} ℂ (row s).table_laws)) = 4 :=
  image_card s (tensorClasses s) (A := Realization.onTensor) (tensorClasses_onTensor s)

end CatLib.IzumiXu.Classification
