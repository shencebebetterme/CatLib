/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:46:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.InductionBoundary
public import CatLib.FusionCategory.Pointed.InductionBoundary

/-! # Both descriptions of the Picard boundary for braided graded categories -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec TwistedGradedVec
  DualModuleCategory PointedPicard
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts braid finiteCharacters
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G] [IsAlgClosed k] [CharZero k]
  (a : cocycles G kˣ) (P : SubgroupDatum (assoc a))
local notation "T" => Vec a
local notation "M" => RightModules (Mon.X P.alg)
local notation "D" => DualModuleCategory T M k
local notation "J" => centerAction T M k ⋙ Center.forget D
local notation "L" => GradedVec.line k
local notation "I" => positiveInduction k T M
local notation "N" => FusionCenter.reverseBraided (A := T) ⋙ (J)
local instance (X : T) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

open SemisimpleModuleModel
open TwistedGradedVec.SubgroupDatum
set_option backward.isDefEq.respectTransparency false

/-- The line calculation determines the comparison on the whole category.
The comparison respects the tensorators of both inductions. -/
theorem monoidal_boundary_iff (b : BothInductions a P) (S : LinearBraidedEquivalence k (T) (T)) :
    MonoidallyIsomorphic (I) (S.equiv.functor ⋙ N) ↔
      orthogonalEquiv a (BraidedAutEquivClass.of S) =
        PointedPicard.boundary (form a) (parameter a P b).element := by
  obtain ⟨B,h⟩ := induction_boundary k (T) (M) b.1 b.2
  have j := (h B).mpr rfl
  obtain ⟨e,_⟩ := j
  have w : orthogonalEquiv a (BraidedAutEquivClass.of B) =
      PointedPicard.boundary (form a) (parameter a P b).element := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    let y := (orthogonalEquiv a (BraidedAutEquivClass.of B)).val x
    exact ((induction_on_lines_iff a P b x y).mp
      ⟨e.app (L x) ≪≫ (N).mapIso ((gradingMarking a).autEquiv_iso B x).some⟩).symm
  rw [h,← w,(orthogonalEquiv a).injective.eq_iff]

/-- The stabilizer bijection intertwines restriction to the negative
section of the center with the induction boundary (23). -/
theorem induction_restriction (b : BothInductions a P) (S : LinearBraidedEquivalence k (T) (T)) :
    MonoidallyIsomorphic (I) (S.equiv.functor ⋙ N) ↔
      BraidedAutEquivClass.of S = (autoCrossedModule a).boundary (picardStabilizer a
        ⟨Quotient.mk _ P.model,(invertibleClass_model a P).mpr b⟩) := by
  rw [monoidal_boundary_iff a P b,← (orthogonalEquiv a).injective.eq_iff,boundary_coordinates]
  unfold picardStabilizer
  rw [Equiv.trans_apply,parameter_model,Equiv.trans_apply]
  change _ ↔ _ = PointedPicard.boundary (form a)
    (stabilizerEquiv a ((stabilizerEquiv a).symm _))
  rw [MulEquiv.apply_symm_apply]
  rfl

end CatLib.AbelianThreeCocycle
