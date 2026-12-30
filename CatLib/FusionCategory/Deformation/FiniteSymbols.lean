/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:48:59 +08:00
-/
module

public import CatLib.AlgebraicGeometry.FinitePoints
public import CatLib.FusionCategory.Deformation.ModularExtension

/-! # A finite field of definition for prescribed numerical data

Fix an algebraically closed overfield of the coefficient field. A proper
joint ideal gives a single finite subextension over which the entire
solution is defined, including the inverse matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] (N : Rules I M)
variable (dual : I → I) (inv : Function.Involutive dual)
  (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))
  (θ : I → kˣ) (d : I → k)

/-- The ideal for prescribed phases and dimensions is proper precisely when
the symbols exist over a finite subextension of the chosen overfield. -/
theorem modularIdeal_ne_top_iff_finite (K : Type z)
    [Field K] [Algebra k K] [IsAlgClosed K] :
    N.modularIdeal dual inv vac θ d ≠ ⊤ ↔
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∃ P : N.RigidForm E, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
        B.HasMonodromy (Units.map (algebraMap k E).toMonoidHom ∘ θ) ∧
        P.HasDimensions B (Units.map (algebraMap k E).toMonoidHom ∘ θ) (algebraMap k E ∘ d) := by
  rw [Affine.polynomial_ne_top_iff_finite _ K]
  simp_rw [N.modularZeroLocus_extension_iff dual inv vac θ d]

end CatLib.FusionMultiplicity.Rules
