/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:06:57 +08:00
-/
module

public import CatLib.LieTheory.SerreSpanning
public import CatLib.HopfAlgebra.Quantum.Reducibility.JointEigen
public import Mathlib.LinearAlgebra.DFinsupp

/-! # Homogeneous kernels in the Serre presentation

The images of the root-lattice pieces lie in joint eigenspaces for the adjoint
actions of the images of the Cartan generators. In finite type their weights
separate the degrees, so the kernel splits into homogeneous pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Serre
open QuantumGroup

variable {k I L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- The images of distinct simultaneous adjoint weight spaces remain
independent, even when some of them are killed by the homomorphism. -/
theorem iSupIndep_map_of_lie_weights {M J : Type*} [LieRing M] [LieAlgebra k M]
    (σ : M →ₗ⁅k⁆ L) (H : I → M) (hh : ∀ i j, ⁅H i, H j⁆ = 0)
    (U : J → Submodule k M) {χ : J → I → k} (hχ : Function.Injective χ)
    (he : ∀ j, ∀ x ∈ U j, ∀ i, ⁅H i, x⁆ = χ j i • x) :
    iSupIndep fun j => (U j).map σ.toLinearMap := by
  let T := fun i => LieAlgebra.ad k L (σ (H i))
  have hc (i j : I) : Commute (T i) (T j) := by
    refine LinearMap.ext fun y => ?_
    change ⁅σ (H i), ⁅σ (H j), y⁆⁆ = ⁅σ (H j), ⁅σ (H i), y⁆⁆
    rw [leibniz_lie, ← σ.map_lie, hh, map_zero, zero_lie, zero_add]
  refine ((iSupIndep_iInf_maxGenEigenspace T hc).comp hχ).mono ?_
  rintro j _ ⟨x, hx, rfl⟩
  refine mem_iInf_maxGenEigenspace_of_apply_eq_smul T (fun i => ?_)
  change ⁅σ (H i), σ x⁆ = χ j i • σ x
  rw [← σ.map_lie, he j x hx i, map_smul]

/-- The kernel is spanned by its intersections with the pieces as soon
as their images are independent. No finite-dimensionality is required. -/
theorem ker_eq_iSup_inf_of_iSupIndep_map {M N J : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (U : J → Submodule k M) (hU : iSup U = ⊤)
    (hi : iSupIndep fun j => (U j).map f) :
    LinearMap.ker f = ⨆ j, LinearMap.ker f ⊓ U j := by
  classical
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  intro x hx
  obtain ⟨v, hv, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp U x).mp (hU ▸ Submodule.mem_top)
  have hz : ∑ j ∈ v.support, f (v j) = 0 := by
    rw [← map_sum]
    change f (v.sum fun _ y => y) = 0
    rw [hsum]
    exact hx
  have hv0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi v.support
    (fun j => f (v j)) (fun j _ => ⟨_, hv j, rfl⟩) hz
  rw [← hsum]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.mem_iSup_of_mem j (Submodule.mem_inf.mpr ⟨hv0 j hj, hv j⟩)

variable [CharZero k] [DecidableEq I] [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (σ : Matrix.ToLieAlgebra k (Matrix.of C.A) →ₗ⁅k⁆ L)

include hC

/-- The kernel of a map from a Serre Lie algebra splits by root degree. -/
theorem ker_eq_iSup_inf_piece :
    LinearMap.ker σ.toLinearMap = ⨆ μ, LinearMap.ker σ.toLinearMap ⊓ piece k C μ := by
  refine ker_eq_iSup_inf_of_iSupIndep_map _ _ (iSup_piece_eq_top k C)
    (iSupIndep_map_of_lie_weights σ (genH k (Matrix.of C.A)) isSerreFamily_gen.lie_H_H
      _ (χ := fun μ i => (C.toWeight μ i : k)) ?_ ?_)
  · exact fun _ _ h => hC.toWeight_injective (funext fun i => Int.cast_injective (congrFun h i))
  · intro μ x hx i
    rw [Int.cast_smul_eq_zsmul]
    exact lie_H_of_mem_piece k C hx i

/-- A noninjective Lie map kills a nonzero homogeneous vector. -/
theorem exists_ne_zero_mem_piece_of_not_injective (hσ : ¬ Function.Injective σ) :
    ∃ μ x, x ∈ piece k C μ ∧ x ≠ 0 ∧ σ x = 0 := by
  by_contra! h
  apply hσ
  change Function.Injective σ.toLinearMap
  rw [← LinearMap.ker_eq_bot, ker_eq_iSup_inf_piece C hC σ, eq_bot_iff]
  refine iSup_le fun μ x hx => ?_
  change x = 0
  exact Classical.byContradiction fun hne => h μ x hx.2 hne hx.1

end CatLib.Serre
