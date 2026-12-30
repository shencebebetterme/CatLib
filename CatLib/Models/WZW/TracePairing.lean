/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:32:49 +08:00
-/
module

public import CatLib.Models.WZW.Positive
public import CatLib.FusionCategory.Unitarity.LeftStrict
public import CatLib.Models.WZW.TiltingQuotient

/-! # Hermitian trace forms in the quantum-group realization

At every nonnegative level, including the one-point alcove, the matrix
adjoint in multiplicity spaces gives positive Hermitian forms for the
original ribbon pivot. The trace assertion also holds for any other
C*-structure on this linear category. This does not assert compatibility
of an arbitrary choice of multiplicity bases with tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (t : DynkinType) (k : ℕ)

/-- The twist and the right quantum trace use the same adjoints. -/
theorem quantumModel_positivePairing [CStarCategory (W t k)] :
    let r := RibbonCategory.ribbon (C := W t k)
    (∀ X, IsUnitaryIso (r.θ.app X)) ∧
      r.toBraidingTwist.toPivotal.PositivePairing (𝟭 (W t k)) :=
  ⟨(RibbonCategory.ribbon (C := W t k)).twist_unitary,
    (quantumModel_positive t k).positivePairing⟩

/-- Conjugate-linear adjoints with positive definite Hermitian trace forms
on all intertwiner spaces of the semisimplified quantum model. -/
theorem quantumModel_exists_dagger_forms_positive :
    ∃ _ : CStarCategory (W t k),
      let r := RibbonCategory.ribbon (C := W t k)
      (∀ X, IsUnitaryIso (r.θ.app X)) ∧
        r.toBraidingTwist.toPivotal.PositivePairing (𝟭 (W t k)) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := W t k)
  obtain ⟨d⟩ := Semisimple.nonempty_cstar (W t k) (IsMultifusionCategory.semisimple (k := ℂ))
  exact ⟨d, quantumModel_positivePairing t k⟩

/-- The intrinsic ribbon on the negligible quotient is positive. -/
theorem alcoveQuotient_positive :
    PositiveRibbon (RibbonCategory.ribbon (C := AlcoveQuotient t k)) :=
  (quantumModel_positive t k).of_preservesTwist (alcoveComparison t k) (alcoveComparison_twist t k)

/-- The actual quotient and the native category admit compatible adjoints
with positive forms, calculated with the original ribbon in each category. -/
theorem alcoveComparison_exists_dagger :
    ∃ (_ : CStarCategory (W t k)) (_ : CStarCategory (AlcoveQuotient t k)),
      let r := RibbonCategory.ribbon (C := W t k)
      let s := RibbonCategory.ribbon (C := AlcoveQuotient t k)
      Unitary.PreservesDagger (alcoveComparison t k) ∧
      (∀ X, IsUnitaryIso (r.θ.app X)) ∧ (∀ X, IsUnitaryIso (s.θ.app X)) ∧
      r.toBraidingTwist.toPivotal.PositivePairing (𝟭 (W t k)) ∧
      s.toBraidingTwist.toPivotal.PositivePairing (𝟭 (AlcoveQuotient t k)) ∧
      r.toBraidingTwist.toPivotal.PositivePairing (alcoveComparison t k) := by
  obtain ⟨d,u,p⟩ := quantumModel_exists_dagger_forms_positive t k
  let ff := Functor.FullyFaithful.ofFullyFaithful (alcoveComparison t k)
  let c := CStarCategory.ofFullyFaithful ff
  exact ⟨d,c,fun _ => ff.map_preimage _,u,
    (RibbonCategory.ribbon (C := AlcoveQuotient t k)).twist_unitary,p,
    (alcoveQuotient_positive t k).positivePairing,
    RibbonStructure.positivePairing_map (quantumModel_positive t k)
      (alcoveComparison t k) (alcoveComparison_twist t k)⟩

/-- Present the native WZW category with adjoints respecting binary tensors,
the unitors, crossings, twists and the positive trace. -/
theorem quantumModel_hasBinaryDagger :
    (RibbonCategory.ribbon (C := W t k)).HasBinaryDagger :=
  (quantumModel_positive t k).hasBinaryDagger

/-- The corresponding result for the quotient of the alcove tensor category. -/
theorem alcoveQuotient_hasBinaryDagger :
    (RibbonCategory.ribbon (C := AlcoveQuotient t k)).HasBinaryDagger :=
  (alcoveQuotient_positive t k).hasBinaryDagger

/-- In the strict word model, tensoring on the left by any object preserves
adjoints. All single-letter representatives have unitary crossings. -/
theorem quantumModel_hasStrictLeftDagger :
    (RibbonCategory.ribbon (C := W t k)).HasStrictLeftDagger :=
  (quantumModel_positive t k).hasStrictLeftDagger

theorem alcoveQuotient_hasStrictLeftDagger :
    (RibbonCategory.ribbon (C := AlcoveQuotient t k)).HasStrictLeftDagger :=
  (alcoveQuotient_positive t k).hasStrictLeftDagger

end CatLib.WZW
