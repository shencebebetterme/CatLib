/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:31:15 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingAlgebra
public import CatLib.FusionCategory.Deformation.ModularEquations

/-! # The joint ideal for a recoupling, braiding, twists and dimensions

Over any field the rational points detect numerical realizations. Over
an algebraically closed field, properness suffices. The construction uses
the same variables as the joint ideal of the associator and the braiding.
No nonzero condition on the proposed dimensions is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] (N : Rules I M)
open MvPolynomial
variable {U : Type z} (dual : I → I) (inv : Function.Involutive dual)
  (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))
  (θ : I → kˣ) (d : I → k)

/-- There is one double-braiding equation per ordered pair of slots and
one dimension equation per label. -/
theorem modularEquations_finite : (N.modularEquations (U := U) dual inv vac θ d).Finite := by
  let f : (Σ a b c : I, N.Slot a b c × N.Slot a b c) → MvPolynomial (N.SymbolCoordinate U) k :=
    fun ⟨a, b, c, i, j⟩ => N.monodromyPolynomial θ a b c i j
  refine Set.Finite.union ((Set.finite_range f).subset ?_) (Set.finite_range _)
  rintro _ ⟨a, b, c, i, j, rfl⟩
  exact ⟨⟨a, b, c, i, j⟩, rfl⟩

/-- The joint test with arbitrary auxiliary coordinates and equations. -/
theorem modularZeroLocus_with (Q : Set (MvPolynomial (N.SymbolCoordinate U) k)) :
    (zeroLocus k (N.symbolIdeal (N.modularEquations dual inv vac θ d ∪ Q))).Nonempty ↔
    ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy θ ∧ P.HasDimensions B θ d ∧
        ∃ x : U → k, ∀ p ∈ Q, aeval (N.symbolPoint P.data B x) p = 0 :=
  (N.symbolZeroLocus_nonempty_iff _).trans (N.modular_points_iff dual inv vac θ d Q)

/-- Properness detects the same solutions over an algebraically closed
field. Only the variables need be finite. -/
theorem modularIdeal_with_ne_top_iff [Finite U] [IsAlgClosed k]
    (Q : Set (MvPolynomial (N.SymbolCoordinate U) k)) :
    N.symbolIdeal (N.modularEquations dual inv vac θ d ∪ Q) ≠ ⊤ ↔
    ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy θ ∧ P.HasDimensions B θ d ∧
        ∃ x : U → k, ∀ p ∈ Q, aeval (N.symbolPoint P.data B x) p = 0 :=
  (N.symbolIdeal_ne_top_iff _).trans (N.modular_points_iff dual inv vac θ d Q)

/-- The joint ideal needs no auxiliary coordinates. -/
def modularIdeal : Ideal (MvPolynomial (N.SymbolCoordinate PEmpty.{z+1}) k) :=
  N.symbolIdeal (N.modularEquations dual inv vac θ d)

theorem modularIdeal_fg : (N.modularIdeal dual inv vac θ d).FG :=
  N.symbolIdeal_fg _ (N.modularEquations_finite dual inv vac θ d)

/-- The quotient is a finitely presented coordinate algebra. -/
theorem modularAlgebra_finitePresentation :
    Algebra.FinitePresentation k
      (MvPolynomial (N.SymbolCoordinate PEmpty.{z+1}) k ⧸ N.modularIdeal dual inv vac θ d) :=
  N.symbolAlgebra_finitePresentation _ (N.modularEquations_finite dual inv vac θ d)

/-- Rational points detect the specified numerical data over any field. -/
theorem modularZeroLocus_nonempty_iff :
    (zeroLocus k (N.modularIdeal dual inv vac θ d)).Nonempty ↔
    ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy θ ∧ P.HasDimensions B θ d := by
  simpa [modularIdeal] using
    N.modularZeroLocus_with (U := PEmpty.{z+1}) dual inv vac θ d ∅

/-- Over an algebraically closed field one can test existence by the single
condition that the joint ideal is proper. -/
theorem modularIdeal_ne_top_iff [IsAlgClosed k] :
    N.modularIdeal dual inv vac θ d ≠ ⊤ ↔
    ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy θ ∧ P.HasDimensions B θ d := by
  simpa [modularIdeal] using
    N.modularIdeal_with_ne_top_iff (U := PEmpty.{z+1}) dual inv vac θ d ∅

end CatLib.FusionMultiplicity.Rules
