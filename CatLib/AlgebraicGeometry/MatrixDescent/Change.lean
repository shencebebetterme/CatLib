/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:18:47 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Projection
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Change of basis and the equalizer criterion for descent -/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

variable (σ τ : K →+* L)

/-- Apply a field embedding to all the matrices in a family. -/
def mapFrames : Frames d K →* Frames d L where
  toFun f i := GeneralLinearGroup.map σ (f i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem Slot.matrix_map (s : Slot ι) (f : Frames d K) :
    s.matrix (mapFrames σ f) = (s.matrix f).map σ := by
  cases s with
  | unit => exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  | single i => rfl
  | pair i j =>
    ext a b
    exact (map_mul σ _ _).symm

/-- The comparison induced by the same change of coordinates in both copies. -/
def transition (f : Frames d K) : Frames d L :=
  (mapFrames τ f)⁻¹ * mapFrames σ f

theorem intertwines_iff (a : Arrow d K) (f : Frames d K) :
    a.Intertwines σ τ (transition σ τ f) ↔ (a.change f).map σ = (a.change f).map τ := by
  have left {x y : Matrix (Slot.index d a.cod) (Slot.index d a.dom) L} :
      x = y ↔ a.cod.matrix (mapFrames τ f) * x = a.cod.matrix (mapFrames τ f) * y := by
    refine ⟨fun e => by rw [e], fun h => ?_⟩
    have e := congrArg (a.cod.matrix (mapFrames τ f)⁻¹ * ·) h
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,Slot.matrix_inv_mul,Matrix.one_mul,
      Matrix.one_mul] at e
  have right {x y : Matrix (Slot.index d a.cod) (Slot.index d a.dom) L} :
      x = y ↔ x * a.dom.matrix (mapFrames σ f) = y * a.dom.matrix (mapFrames σ f) := by
    refine ⟨fun e => by rw [e], fun h => ?_⟩
    have e := congrArg (· * a.dom.matrix (mapFrames σ f)⁻¹) h
    rwa [Matrix.mul_assoc,Matrix.mul_assoc,← Slot.matrix_mul,mul_inv_cancel,
      Slot.matrix_one,Matrix.mul_one,Matrix.mul_one] at e
  rw [Arrow.Intertwines,left,transition,Arrow.change]
  conv_rhs => rw [right]
  simp only [Matrix.map_mul,← Slot.matrix_map,map_inv,Slot.matrix_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,← Slot.matrix_mul,mul_inv_cancel,Slot.matrix_one,Matrix.one_mul,
    Slot.matrix_inv_mul,Matrix.mul_one]

open scoped TensorProduct

/-- The two linearly disjoint copies of the extension intersect
precisely in the ground field. -/
theorem ground_of_eq {k : Type*} [Field k] [Algebra k K] [Algebra k L]
    (s t : K →ₐ[k] L)
    (inj : Function.Injective (Algebra.TensorProduct.lift s t (fun _ _ => Commute.all _ _)))
    (x : K) (eq : s x = t x) : ∃ b : k, x = algebraMap k K b := by
  have e : (1 : K) ⊗ₜ[k] x = x ⊗ₜ[k] (1 : K) := by
    apply inj
    simp [eq]
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨φ x,?_⟩
  have h := congrArg (fun z => TensorProduct.lid k K
    (TensorProduct.map φ (LinearMap.id : K →ₗ[k] K) z)) e
  simpa [hφ,Algebra.smul_def] using h

end CatLib.Affine.MatrixDescent
