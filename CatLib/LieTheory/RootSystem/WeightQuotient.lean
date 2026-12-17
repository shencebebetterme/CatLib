/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:48:59 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.Weights
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # Finite index of the root lattice in the weight lattice -/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory
open RootPairing Module

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [P.IsRootSystem]
  [P.IsCrystallographic] (b : P.Base)

omit [CharZero K] [P.IsRootSystem] [P.IsCrystallographic] in
/-- Every coroot takes integral values on weights. -/
theorem integer_coroot (x : integralWeights P) (i : ι) :
    ∃ z : ℤ, (z : K) = P.coroot' i x := (Submodule.mem_iInf _).mp x.property i

/-- The weight lattice embeds in the integral coordinate space indexed by the
simple coroots. Its coordinates are the integer coroot evaluations. -/
def weightIntegerCoordinates : integralWeights P →ₗ[ℤ] (b.support → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x i => Classical.choose (integer_coroot P x i)
      map_zero' := by
        ext i
        apply Int.cast_injective (α := K)
        simp
      map_add' := by
        intro x y
        ext i
        apply Int.cast_injective (α := K)
        simp only [Pi.add_apply, Int.cast_add, Classical.choose_spec (integer_coroot P _ _)]
        exact map_add _ _ _ }

omit [P.IsCrystallographic] in
/-- Evaluations on the simple coroot basis distinguish weights. -/
theorem weightIntegerCoordinates_injective : Function.Injective (weightIntegerCoordinates P b) := by
  intro x y he
  apply Subtype.ext
  apply P.toPerfPair.injective
  apply b.toCoweightBasis.ext
  intro i
  have hx := Classical.choose_spec (integer_coroot P x i)
  have hy := Classical.choose_spec (integer_coroot P y i)
  rw [b.toCoweightBasis_apply]
  change P.coroot' i x = P.coroot' i y
  rw [← show (weightIntegerCoordinates P b x i : K) = P.coroot' i x from hx,
    ← show (weightIntegerCoordinates P b y i : K) = P.coroot' i y from hy, he]

include b in
/-- For a crystallographic root system with a base, the quotient P/Q is finite.
The simple roots give the lower rank bound and integral coroot coordinates give
the upper one, so the finite free abelian groups have equal rank. -/
theorem finite_weightLattice_quot_rootLattice :
    Finite (integralWeights P ⧸ (P.rootSpan ℤ).comap (integralWeights P).subtype) := by
  classical
  let W := integralWeights P
  let Q := (P.rootSpan ℤ).comap W.subtype
  have : IsNoetherian ℤ W :=
    isNoetherian_of_injective (weightIntegerCoordinates P b) (weightIntegerCoordinates_injective P b)
  have : Module.Finite ℤ W := Module.IsNoetherian.finite ℤ W
  have : Module.Free ℤ W :=
    Module.Free.of_equiv (LinearEquiv.ofInjective (weightIntegerCoordinates P b)
      (weightIntegerCoordinates_injective P b)).symm
  have hr (i : b.support) : P.root i ∈ P.rootSpan ℤ := Submodule.subset_span ⟨i, rfl⟩
  let roots (i : b.support) : Q := ⟨⟨P.root i, rootLattice_le_integralWeights P (hr i)⟩, hr i⟩
  have li : LinearIndependent ℤ roots := by
    apply LinearIndependent.of_comp (W.subtype.comp Q.subtype)
    change LinearIndependent ℤ (fun i : b.support => P.root i)
    simpa only [← b.toWeightBasis_apply] using b.toWeightBasis.linearIndependent.restrict_scalars' ℤ
  apply Submodule.finiteQuotientOfFreeOfRankEq Q
  apply le_antisymm Q.finrank_le
  calc
    finrank ℤ W ≤ finrank ℤ (b.support → ℤ) :=
      (weightIntegerCoordinates P b).finrank_le_finrank_of_injective (weightIntegerCoordinates_injective P b)
    _ = Fintype.card b.support := by simp
    _ ≤ finrank ℤ Q := li.fintype_card_le_finrank

end CatLib.LieTheory
