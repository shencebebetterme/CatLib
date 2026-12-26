/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:36:32 +08:00
-/
module

public import CatLib.QuantumTopology.VecG
public import CatLib.QuantumTopology.CStarTensor
public import CatLib.QuantumTopology.UnitaryGrading
public import Canon.Lemmas.TensorCat.Unitarise.LatticeExample

/-! # The non-unitarizable lattice twist (R733)

This is a concrete semisimple C*-tensor category with infinite simple rank.
It has the same homogeneous lines as CatLib's graded vector spaces.
The specified equivalence admits a polar factorization but cannot itself
be replaced by a unitarily monoidal functor up to monoidal isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology.GradedTwist
open CategoryTheory MonoidalCategory TensorCat.VecG groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Graded
variable {G : Type*} [Group G] (ω : mulCocycles₃ G ℂˣ)
local notation "V" => TensorCat.VecG ℂ ω

/-- The Hilbert adjoint on homogeneous matrices with its complete C*-norm. -/
@[instance_reducible] def matrixCStar : CStarCategory (V) := by
  let := isSemisimpleCStarCategory ω
  exact (cstar_of_norm (V)).choose

theorem matrixCStar_dagger :
    (matrixCStar ω).toDaggerCategory = underlyingDagger (V) := by
  let := isSemisimpleCStarCategory ω
  exact (cstar_of_norm (V)).choose_spec

theorem semisimple : CStarCategory.SemisimpleDagger (V) := by
  let := isSemisimpleCStarCategory ω
  exact semisimpleDagger (V)

theorem matrixMonoidal [IsUnitaryCocycle ω] :
    letI := matrixCStar ω
    UnitaryMonoidalCategory (V) := by
  let := isCStarTensorCategory ω
  change @UnitaryMonoidalCategory (V) _ _ (matrixCStar ω).toDaggerCategory
  rw [matrixCStar_dagger]
  let : DaggerCategory (V) := underlyingDagger (V)
  exact unitaryMonoidal (V)

theorem unitary_iff (F : V ⥤ V) [F.Monoidal] :
    letI := matrixCStar ω
    Unitary.IsUnitary F ↔ TensorCat.IsUnitaryMonoidalFunctor F := by
  let := matrixCStar ω
  change @Unitary.IsUnitary (V) (V) _ _ _ _ (matrixCStar ω).toDaggerCategory
    (matrixCStar ω).toDaggerCategory F _ ↔ _
  rw [matrixCStar_dagger]
  let : DaggerCategory (V) := underlyingDagger (V)
  exact ⟨fun h => ⟨fun ⦃_ _⦄ f => h.map f,h.tensor,h.unit⟩,
    fun h => ⟨fun f => h.1 f,h.2.2,h.2.1⟩⟩

/-- A polar factorization on graded spaces with no condition on the size
of the grading group. -/
theorem polar [IsUnitaryCocycle ω] (F : V ⥤ V) [F.Monoidal] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] :
    letI := matrixCStar ω
    Unitary.HasPolarFactorization F := by
  let := matrixCStar ω
  let := matrixMonoidal ω
  exact Unitary.semisimple_polar (semisimple ω) F

end Graded

section Criterion
variable {G : Type*} [CommGroup G] {ω : mulCocycles₃ G ℂˣ} {ψ : G → G → ℂˣ}
local notation "V" => TensorCat.VecG ℂ ω

theorem exists_unitary_replacement_iff (h : Coherent ω ψ) :
    letI := matrixCStar ω
    (∃ (F : V ⥤ V) (_ : F.Monoidal) (i : relabel ω ≅ F), F.Additive ∧ F.Linear ℂ ∧
        F.IsEquivalence ∧ Unitary.IsUnitary F ∧
        (letI := relabelMonoidal ψ h; NatTrans.IsMonoidal i.hom)) ↔
      ∀ a b, ‖(ψ a b : ℂ)‖ = ‖(ψ b a : ℂ)‖ := by
  let := matrixCStar ω
  rw [← unitarizable_iff h]
  exact exists_congr fun F => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => unitary_iff ω F
end Criterion

abbrev lattice := Multiplicative (ℤ × ℤ)
abbrev trivial : mulCocycles₃ lattice ℂˣ := 1
abbrev Space := TensorCat.VecG ℂ trivial

theorem infinite : Infinite (SimpleClass Space) :=
  Infinite.of_injective ((simpleClassEquiv ℂ trivial).trans (labels Space).symm)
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
    not_iso_isUnitaryMonoidalFunctor_latticeTwist F ((unitary_iff _ F).mp h) i⟩

end CatLib.QuantumTopology.GradedTwist
