/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:34:09 +08:00
-/
module

public import CatLib.LinearAlgebra.PureTensor

/-! # Detecting the range of a tensor product of linear maps -/

@[expose] public section
namespace CatLib
open scoped TensorProduct
variable {k : Type*} [Field k] {U V W Z : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module k U] [Module k V] [Module k W] [Module k Z]

/-- For a pure tensor in the image, a nonzero second component forces
the first component to be in the first image. -/
theorem left_mem_range_of_tmul {f : U →ₗ[k] W} {g : V →ₗ[k] Z} {w : W} {z : Z}
    (h : w ⊗ₜ[k] z ∈ LinearMap.range (TensorProduct.map f g)) (hz : z ≠ 0) :
    w ∈ LinearMap.range f := by
  obtain ⟨x,hx⟩ := h
  have hq : (LinearMap.range f).mkQ w ⊗ₜ[k] z = 0 := by
    let Q := TensorProduct.map (LinearMap.range f).mkQ (LinearMap.id (R := k) (M := Z))
    change Q (w ⊗ₜ[k] z) = _
    rw [← hx, ← LinearMap.comp_apply]
    simp only [Q, ← TensorProduct.map_comp, LinearMap.range_mkQ_comp,
      TensorProduct.map_zero_left, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mp ((tmul_eq_zero_iff _ _).mp hq |>.resolve_right hz)

/-- For a pure tensor in the image, a nonzero first component forces
the second component to be in the second image. -/
theorem right_mem_range_of_tmul {f : U →ₗ[k] W} {g : V →ₗ[k] Z} {w : W} {z : Z}
    (h : w ⊗ₜ[k] z ∈ LinearMap.range (TensorProduct.map f g)) (hw : w ≠ 0) :
    z ∈ LinearMap.range g := by
  apply left_mem_range_of_tmul (f := g) (g := f) _ hw
  obtain ⟨x,hx⟩ := h
  exact ⟨TensorProduct.comm k U V x, by rw [TensorProduct.map_comm, hx, TensorProduct.comm_tmul]⟩

/-- A nonzero pure tensor belongs to the image precisely when both factors do. -/
theorem tmul_mem_range_iff {f : U →ₗ[k] W} {g : V →ₗ[k] Z} {w : W} {z : Z}
    (hw : w ≠ 0) (hz : z ≠ 0) :
    w ⊗ₜ[k] z ∈ LinearMap.range (TensorProduct.map f g) ↔
      w ∈ LinearMap.range f ∧ z ∈ LinearMap.range g := by
  refine ⟨fun h => ⟨left_mem_range_of_tmul h hz, right_mem_range_of_tmul h hw⟩, ?_⟩
  rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact ⟨x ⊗ₜ[k] y, rfl⟩

end CatLib
