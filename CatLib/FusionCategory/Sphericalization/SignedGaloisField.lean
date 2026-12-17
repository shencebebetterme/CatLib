/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:12:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedGaloisUnits
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.NumberTheory.ComplexEmbeddings

/-! # Signed Galois comparison at every embedding of the common dimension field -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit BalancedCover CentralInvolution
open scoped Classical
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory centerRigid
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

section
variable [Fintype (SimpleClass (Cover C))]

/-- The pivotal character of the cover with values in its own dimension field. -/
def liftedDimensionCharacter : GrothendieckRing (Cover C) →+* dimensionField C := by
  let P := pivotalCharacter (coverPivotal C)
  apply P.codRestrict (dimensionField C)
  intro x
  rw [←(simpleBasis (C := Cover C) ℂ).sum_repr x,map_sum]
  refine (dimensionField C).sum_mem (fun i _ => ?_)
  rw [map_zsmul,simpleBasis_apply]
  rw [zsmul_eq_mul]
  exact (dimensionField C).mul_mem ((dimensionField C).intCast_mem _) (by simpa [P] using coverDimension_mem_dimensionField (C := C) i.rep)

@[simp] theorem liftedDimensionCharacter_coe (x : GrothendieckRing (Cover C)) :
    (liftedDimensionCharacter C x : ℂ) = pivotalCharacter (coverPivotal C) x := rfl

end

/-- Formal codegrees of genuine signed quotient characters lie in the
dimension field. -/
theorem signedQuotientCodegree_mem (χ : signedGrothendieckRing C →+* ℂ) :
    signedQuotientCodegree C χ ∈ dimensionField C := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  have h := halfCodegree_mem_dimensionField (χ.comp (quotientMap (signClass C + 1)))
  rwa [signedQuotientCodegree_pullback,mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at h

/-- The signed quotient basis computes a totally positive d-number for every
complex character, without commutativity or self-duality assumptions. -/
theorem signedQuotientCodegree_conditions (χ : signedGrothendieckRing C →+* ℂ) :
    IsTotallyPositiveAlgebraic (signedQuotientCodegree C χ) ∧ IsDNumber (signedQuotientCodegree C χ) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let := Module.Finite.of_basis (signedGrothendieckBasis C)
  let ρ := χ.comp (quotientMap (signClass C + 1))
  have eq : dualCodegree ρ = 2 * signedQuotientCodegree C χ := signedQuotientCodegree_pullback C χ
  have pos := (dualCodegree_totallyPositive ρ).div_natCast (by decide : 0 < 2)
  rw [eq] at pos
  refine ⟨by simpa using pos,dNumber_of_codegree_lift (C := C) ?_ ⟨ρ,eq⟩⟩
  have int (x : signedGrothendieckRing C) : IsIntegral ℤ (χ x) := (IsIntegral.of_finite ℤ x).map χ.toIntAlgHom
  exact IsIntegral.sum _ fun i _ => (int _).mul (int _)

variable [Fintype (SimpleClass (Cover C))] [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))]

/-- For each complex embedding of the dimension field, its pivotal
character constituent realizes the codegree ratios in the integral signed quotient. -/
theorem signedGaloisUnit_at_embedding (φ : dimensionField C →ₐ[ℚ] ℂ) :
    ∃ B : ↥(inducedUnitSupport (C := Cover C)),
      HasTransferCharacter (coverPivotal C) B.1.rep (φ.toRingHom.comp (liftedDimensionCharacter C)) ∧
      IsUnit (quotientMap (signClass C + 1) (GrothendieckRing.of B.1.rep.1)) ∧
      ∀ χ : signedGrothendieckRing C →+* ℂ, χ (quotientMap (signClass C + 1) (GrothendieckRing.of B.1.rep.1)) =
        signedQuotientCodegree C χ / φ ⟨signedQuotientCodegree C χ,signedQuotientCodegree_mem C χ⟩ := by
  let := dimensionField_finite C
  obtain ⟨σ,hσ⟩ := extend_complex_embedding (dimensionField C) φ
  obtain ⟨B,hB,u,val⟩ := exists_signedGaloisUnit_of_automorphism C σ.toRingEquiv
  refine ⟨B,?_,u,fun χ => (val χ).trans (congrArg (_ / ·) (hσ ⟨_,signedQuotientCodegree_mem C χ⟩))⟩
  have eq : σ.toRingEquiv.toRingHom.comp (pivotalCharacter (coverPivotal C)) =
      φ.toRingHom.comp (liftedDimensionCharacter C) := by
    apply RingHom.ext
    intro x
    exact hσ (liftedDimensionCharacter C x)
  exact eq ▸ hB

set_option linter.unusedVariables false in
/-- Specialization of the embedding-indexed signed unit to a commutative cover ring. -/
theorem signedGaloisUnit_of_embedding
    (comm : ∀ i j l : SimpleClass (Cover C), fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep) (φ : dimensionField C →ₐ[ℚ] ℂ) :
    ∃ B : ↥(inducedUnitSupport (C := Cover C)),
      HasTransferCharacter (coverPivotal C) B.1.rep (φ.toRingHom.comp (liftedDimensionCharacter C)) ∧
      IsUnit (quotientMap (signClass C + 1) (GrothendieckRing.of B.1.rep.1)) ∧
      ∀ χ : signedGrothendieckRing C →+* ℂ, χ (quotientMap (signClass C + 1) (GrothendieckRing.of B.1.rep.1)) =
        signedQuotientCodegree C χ / φ ⟨signedQuotientCodegree C χ,signedQuotientCodegree_mem C χ⟩ :=
  signedGaloisUnit_at_embedding C φ

end CatLib.IntrinsicSphericalization

