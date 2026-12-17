/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:26:51 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Global
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Descending a diagram compared over an arbitrary common field -/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [IsAlgClosed k] [IsAlgClosed K]
    (σ τ : K →ₐ[k] L)
    (inj : Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)))

include inj

/-- Enlarge the common comparison field to its algebraic closure.
The original two copies remain linearly disjoint. -/
theorem ground_of_comparison (S : Set (Arrow d K)) (g : Frames d L)
    (h : ∀ a ∈ S, a.Intertwines σ.toRingHom τ.toRingHom g) :
    ∃ f : Frames d K, ∀ a ∈ S, ∀ i j, ∃ b : k, a.change f i j = algebraMap k K b := by
  let j := IsScalarTower.toAlgHom k L (AlgebraicClosure L)
  let σ' := j.comp σ
  let τ' := j.comp τ
  have eq : Algebra.TensorProduct.lift σ' τ' (fun _ _ => Commute.all _ _) =
      j.comp (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)) := by
    ext <;> simp [σ',τ']
  have hi : Function.Injective (Algebra.TensorProduct.lift σ' τ'
      (fun _ _ => Commute.all _ _)) := by
    rw [eq]
    exact j.injective.comp inj
  refine exists_ground_frames σ' τ' hi S (fun D sub => ⟨mapFrames j.toRingHom g,?_⟩)
  intro a ha
  have e := congrArg (fun M => M.map j.toRingHom) (h a (sub ha))
  simp only [Matrix.map_mul] at e
  rw [Arrow.Intertwines,Slot.matrix_map,Slot.matrix_map]
  exact e

end CatLib.Affine.MatrixDescent
