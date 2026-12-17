/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:51:17 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Tensor
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # Passage to the associated graded commutes with tensor products of filtered maps -/

@[expose] public section
noncomputable section

namespace CatLib.SplitGrading
open DirectSum TensorProduct
open scoped TensorProduct
variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (d : SplitGrading k V) (e : SplitGrading k W) (c : SplitGrading k U)

variable {Z : Type*} [AddCommGroup Z] [Module k Z] (b : SplitGrading k Z)

/-- To check that the image of a homogeneous tensor is in a subspace,
it suffices to check this on pure homogeneous tensors. -/
theorem tensorPart_map_le (n : ℕ) (f : V ⊗[k] W →ₗ[k] U) (S : Submodule k U)
    (h : ∀ i j, i + j = n → ∀ x ∈ d.part i, ∀ y ∈ e.part j, f (x ⊗ₜ[k] y) ∈ S) :
    ∀ t ∈ (d.tensor e).part n, f t ∈ S := by
  change (d.tensor e).part n ≤ S.comap f
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, h₀, x, hx, y, hy, rfl⟩
  exact h i j h₀ x hx y hy

theorem tensor_filtered {f : V →ₗ[k] U} {g : W →ₗ[k] Z} (hf : d.Filtered c f)
    (hg : e.Filtered b g) : (d.tensor e).Filtered (c.tensor b) (TensorProduct.map f g) := by
  apply filtered_of_part
  intro n
  refine d.tensorPart_map_le e n _ _ ?_
  rintro i j rfl x hx y hy
  rw [map_tmul]
  exact c.tmul_mem_stage b (hf i _ (d.le_stage le_rfl hx)) (hg j _ (e.le_stage le_rfl hy))

theorem gr_map {f : V →ₗ[k] U} {g : W →ₗ[k] Z} (hf : d.Filtered c f)
    (hg : e.Filtered b g) :
    (d.tensor e).gr (c.tensor b) (TensorProduct.map f g) =
      TensorProduct.map (d.gr c f) (e.gr b g) := by
  refine TensorProduct.ext' fun x y => ?_
  induction x using Decomposition.inductionOn d.part with
  | zero => simp
  | add _ _ a b => simp only [add_tmul, map_add, a, b]
  | homogeneous x =>
    induction y using Decomposition.inductionOn e.part with
    | zero => simp
    | add _ _ a b => simp only [tmul_add, map_add, a, b]
    | homogeneous y =>
      rw [(d.tensor e).gr_of_mem _ _ (d.tmul_mem_tensorPart e x.property y.property),
        map_tmul, map_tmul, d.gr_of_mem _ _ x.property, e.gr_of_mem _ _ y.property]
      exact c.proj_tmul b (hf _ _ (d.le_stage le_rfl x.property))
        (hg _ _ (e.le_stage le_rfl y.property))

theorem gr_rTensor {f : V →ₗ[k] U} (hf : d.Filtered c f) :
    (d.tensor e).gr (c.tensor e) (f.rTensor W) = (d.gr c f).rTensor W := by
  rw [LinearMap.rTensor_def, d.gr_map e c e hf e.filtered_id, gr_id, LinearMap.rTensor_def]

theorem gr_lTensor {g : W →ₗ[k] U} (hg : e.Filtered c g) :
    (d.tensor e).gr (d.tensor c) (g.lTensor V) = (e.gr c g).lTensor V := by
  rw [LinearMap.lTensor_def, d.gr_map e d c d.filtered_id hg, gr_id, LinearMap.lTensor_def]

theorem homogeneous_assoc :
    ((d.tensor e).tensor c).Homogeneous (d.tensor (e.tensor c))
      (TensorProduct.assoc k V W U).toLinearMap := by
  intro n
  refine (d.tensor e).tensorPart_map_le c n _ _ ?_
  rintro i j rfl t ht z hz
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, q, rfl, x, hx, y, hy, rfl⟩ := h
    rw [LinearEquiv.coe_coe, assoc_tmul, Nat.add_assoc]
    exact d.tmul_mem_tensorPart _ hx (e.tmul_mem_tensorPart c hy hz)
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [add_tmul, map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [← smul_tmul', map_smul]
    exact Submodule.smul_mem _ r ha

theorem homogeneous_one_left :
    d.Homogeneous ((scalar k).tensor d) (TensorProduct.mk k k V 1) := by
  intro n x hx
  have h : (1 : k) ∈ (scalar k).part 0 := by simp
  have ht := (scalar k).tmul_mem_tensorPart d h hx
  rw [zero_add] at ht
  exact ht

theorem homogeneous_one_right :
    d.Homogeneous (d.tensor (scalar k)) ((TensorProduct.mk k V k).flip 1) := by
  intro n x hx
  exact d.tmul_mem_tensorPart (scalar k) hx (i := n) (j := 0) (by simp)

end CatLib.SplitGrading
