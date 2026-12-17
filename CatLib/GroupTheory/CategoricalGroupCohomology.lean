/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:54:51 +08:00
-/
module

public import CatLib.TensorCategory.Extension.CoefficientTransport

/-! # Cohomology classes of categorical groups

In the corrected form of EGNO Theorem 2.11.5, a change of labels on the
objects and a change of coefficients must be compatible with the action.
Both sides of the comparison then lie in the same third cohomology group,
with the target coefficients restricted along the change of object labels.
We translate this condition to an equation on multiplicative cocycles.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false

universe u
variable {G H A B : Type u} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {ρ : G →* MulAut A} {σ : H →* MulAut B}
  {ω : G → G → G → A} {η : H → H → H → B}

/-- Restriction along a homomorphism pulls back both the cocycle and the action. -/
theorem IsTwistedThreeCocycle.comap (hη : IsTwistedThreeCocycle σ η) (f : G →* H) :
    IsTwistedThreeCocycle (σ.comp f) (fun a b c => η (f a) (f b) (f c)) := by
  intro a b c d
  simpa only [map_mul, MonoidHom.comp_apply] using hη (f a) (f b) (f c) (f d)

namespace CoefficientTransport

/-- Pullback on cohomology, with the restricted action on the target. -/
def pullback (σ : H →* MulAut B) (f : G →* H) (n : ℕ) :
    groupCohomology (twistedCoefficients σ) n →ₗ[ULift.{u} ℤ]
      groupCohomology (twistedCoefficients (σ.comp f)) n :=
  (groupCohomology.map (A := twistedCoefficients σ)
    (B := twistedCoefficients (σ.comp f)) f (𝟙 _) n).hom

/-- Pullback on third cohomology precomposes all three arguments of a representative. -/
theorem pullback_three (f : G →* H) (hη : IsTwistedThreeCocycle σ η) :
    pullback σ f 3 hη.cohomologyClass = (hη.comap f).cohomologyClass := by
  let V := twistedCoefficients σ
  let W := twistedCoefficients (σ.comp f)
  let z := cocyclesMk (A := V) _ ((twisted_d₃_zero_iff σ η).mpr hη)
  change groupCohomology.map (A := V) (B := W) f (𝟙 W) 3 (π V 3 z) = _
  rw [π_map_apply]
  unfold IsTwistedThreeCocycle.cohomologyClass
  apply congrArg (π W 3)
  apply (ModuleCat.mono_iff_injective (iCocycles W 3)).mp inferInstance
  have eq := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := V) (B := W) f (𝟙 W)) 3) z
  change iCocycles W 3 (cocyclesMap (A := V) (B := W) f (𝟙 W) 3 z) =
    (cochainsMap (A := V) (B := W) f (𝟙 W)).f 3 (iCocycles V 3 z) at eq
  rw [eq, iCocycles_mk]
  dsimp only [z]
  rw [iCocycles_mk]
  rfl

end CoefficientTransport

/-- The corrected equality `φ_*[ω] = f^*[η]` is equivalent to the change of
associator by a two-cochain, with no triviality assumption on either action. -/
theorem IsTwistedThreeCocycle.pushforward_eq_pullback_iff
    (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η)
    (f : G ≃* H) (φ : A ≃* B) (he : ∀ g a, φ (ρ g a) = σ (f g) (φ a)) :
    CoefficientTransport.cohomology (σ := ρ) (τ := σ.comp f.toMonoidHom) φ he 3
        hω.cohomologyClass = CoefficientTransport.pullback σ f.toMonoidHom 3 hη.cohomologyClass ↔
      ∃ j : G → G → B, ∀ a b c, φ (ω a b c) =
        η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c := by
  rw [CoefficientTransport.cohomology_three, CoefficientTransport.pullback_three,
    IsTwistedThreeCocycle.cohomologyClass_eq_iff]
  refine exists_congr fun j => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => ?_
  rw [twistedCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq', ← mul_assoc, ← mul_assoc]
  rfl

/-- Equivalence of triples in the authors' correction to EGNO 2.11.5.
Both the group of objects and the group of unit automorphisms may change. -/
def EquivalentCategoricalGroupClasses (ρ : G →* MulAut A) (σ : H →* MulAut B)
    (ξ : groupCohomology (twistedCoefficients ρ) 3)
    (ζ : groupCohomology (twistedCoefficients σ) 3) : Prop :=
  ∃ (f : G ≃* H) (φ : A ≃* B) (he : ∀ g a, φ (ρ g a) = σ (f g) (φ a)),
    CoefficientTransport.cohomology (σ := ρ) (τ := σ.comp f.toMonoidHom) φ he 3 ξ =
      CoefficientTransport.pullback σ f.toMonoidHom 3 ζ

/-- The equivalence test for classes, using any two cocycle representatives. -/
theorem IsTwistedThreeCocycle.equivalentCategoricalGroupClasses_iff
    (hω : IsTwistedThreeCocycle ρ ω) (hη : IsTwistedThreeCocycle σ η) :
    EquivalentCategoricalGroupClasses ρ σ hω.cohomologyClass hη.cohomologyClass ↔
      ∃ (f : G ≃* H) (φ : A ≃* B), (∀ g a, φ (ρ g a) = σ (f g) (φ a)) ∧
        ∃ j : G → G → B, ∀ a b c, φ (ω a b c) =
          η (f a) (f b) (f c) * twistedCoboundary (σ.comp f.toMonoidHom) j a b c := by
  constructor
  · rintro ⟨f, φ, he, h⟩
    exact ⟨f, φ, he, (hω.pushforward_eq_pullback_iff hη f φ he).mp h⟩
  · rintro ⟨f, φ, he, h⟩
    exact ⟨f, φ, he, (hω.pushforward_eq_pullback_iff hη f φ he).mpr h⟩

end CatLib
