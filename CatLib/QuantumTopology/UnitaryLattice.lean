/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:36:32 +08:00
-/
module

public import CatLib.Models.GradedVec.Scalar.Reconstruction
public import CatLib.QuantumTopology.CStarTensor
public import CatLib.QuantumTopology.UnitaryGrading
public import CatLib.FusionCategory.Unitarity.Lifting.LatticeExample

/-! # The non-unitarizable lattice twist (R733)

This is a concrete semisimple C*-tensor category with infinite simple rank.
It has the same homogeneous lines as CatLib's graded vector spaces.
The specified equivalence admits a polar factorization but cannot itself
be replaced by a unitarily monoidal functor up to monoidal isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology.GradedTwist
open CategoryTheory MonoidalCategory CatLib.TensorCategory.VecG groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Graded
variable {G : Type*} [Group G] (ω : associatorCocycles G ℂˣ)
local notation "V" => CatLib.TensorCategory.VecG ℂ ω

/-- The Hilbert adjoint on homogeneous matrices with its complete C*-norm. -/
@[instance_reducible] def matrixCStar : CStarCategory (V) := by
  let := isSemisimpleCStarCategory ω
  exact (AdmitsCStarNorm.exists_compatible (C := (V))).choose

theorem matrixCStar_dagger :
    (matrixCStar ω).toDaggerCategory = (inferInstance : DaggerCategory (V)) := by
  let := isSemisimpleCStarCategory ω
  exact (AdmitsCStarNorm.exists_compatible (C := (V))).choose_spec

theorem semisimple : CStarCategory.SemisimpleDagger (V) := by
  let := isSemisimpleCStarCategory ω
  exact semisimpleDagger (V)

theorem matrixMonoidal [IsUnitaryCocycle ω] :
    @UnitaryMonoidalCategory (V) _ _ (matrixCStar ω).toDaggerCategory := by
  rw [matrixCStar_dagger]
  exact (isCStarTensorCategory ω).toUnitaryMonoidalCategory

/-- A polar factorization on graded spaces with no condition on the size
of the grading group. -/
theorem polar [IsUnitaryCocycle ω] (F : V ⥤ V) [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] :
    letI := matrixCStar ω
    Unitary.HasPolarFactorization F := by
  let := matrixCStar ω
  let := matrixMonoidal ω
  exact Eq.mp (congrArg (fun d => @Unitary.HasPolarFactorization (V) (V)
    _ _ _ d _ _ _ (matrixCStar ω) F _) (matrixCStar_dagger ω))
    (Unitary.semisimple_polar (semisimple ω) F)

end Graded

abbrev lattice := Multiplicative (ℤ × ℤ)
abbrev trivial : associatorCocycles lattice ℂˣ := 1
abbrev Space := CatLib.TensorCategory.VecG ℂ trivial

theorem infinite : Infinite (SimpleClass Space) :=
  Infinite.of_injective (simpleClassEquiv ℂ trivial)
    (Equiv.injective _)

abbrev twist : Space ⥤ Space := relabel trivial

/-- The positive twist exp(a₁ b₂) on the integer lattice has an
irremovable positive part. No assumptions on the candidate replacement
other than compatibility with dagger and tensor are needed. -/
theorem lattice_obstruction :
    letI := matrixCStar trivial
    letI := relabelMonoidal latticeTwist latticeTwist_cocycle
    Unitary.HasPolarFactorization twist ∧
      ∀ (F : Space ⥤ Space) [F.Monoidal] (i : twist ≅ F), Unitary.IsUnitary F →
        ¬ NatTrans.IsMonoidal i.hom := by
  let := matrixCStar trivial
  let := relabelMonoidal latticeTwist latticeTwist_cocycle
  refine ⟨polar trivial twist, fun F _ i h =>
    not_iso_isUnitaryMonoidalFunctor_latticeTwist F h i⟩

end CatLib.QuantumTopology.GradedTwist
