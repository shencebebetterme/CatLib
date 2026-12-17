/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:58:55 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Coalgebra
public import CatLib.HopfAlgebra.AssociatedGraded.Layer
public import CatLib.HopfAlgebra.CoradicalRadical
public import CatLib.TensorCategory.Tannaka.GroupLikes

/-! # The coproduct preserves the coradical filtration

Write J for the Jacobson radical of the full convolution dual. An element
of stage n annihilates J^(n+1). If i+j exceeds n its coproduct therefore
annihilates J^i ⊗ J^j. Contract one factor at a time to kill the (i,j)
projection, without identifying the dual of an infinite tensor product
with the tensor product of the duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.Coradical
open Coalgebra WithConv TensorProduct FiniteDual
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Choose complements to successive stages of the coradical filtration. -/
def splitting : SplitGrading k C := SplitGrading.ofFiltration (coalgebraCoradicalFiltration k C)
  (coalgebraCoradicalFiltration_mono k C) (coalgebraCoradicalFiltration_exhaustive k C)

theorem stage_eq : (splitting k C).stage = coalgebraCoradicalFiltration k C :=
  SplitGrading.stage_ofFiltration _ _ _

theorem part_zero : (splitting k C).part 0 = coalgebraCoradicalFiltration k C 0 := by
  rw [← SplitGrading.stage_zero, stage_eq]

variable {k C}
local notation "D" => WithConv (C →ₗ[k] k)
local notation "J" => Ring.jacobson D
local notation "d" => splitting k C

theorem proj_eq_zero (i : ℕ) (z : C) (h : ∀ a ∈ ((J)^i : Ideal D), a.ofConv z = 0) :
    (d).proj i z = 0 := by
  cases i with
  | zero =>
    have hz : z = 0 := by
      apply Module.eval_apply_injective k
      refine LinearMap.ext fun f => ?_
      exact (h (toConv f) (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)).trans
        (map_zero f).symm
    rw [hz, map_zero]
  | succ n =>
    have hz := (mem_coalgebraCoradicalFiltration k C n z).mpr h
    rw [← stage_eq] at hz
    exact (d).proj_of_lt hz (Nat.lt_succ_self _)

omit [Coalgebra k C] in
private theorem pair_map_left (a b : C →ₗ[k] k) (t : C ⊗[k] C) :
    pair a b t = b (TensorProduct.lid k C (a.rTensor C t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add _ _ ha hb => simp [ha, hb]

omit [Coalgebra k C] in
private theorem pair_map_right (a b : C →ₗ[k] k) (t : C ⊗[k] C) :
    pair a b t = a (TensorProduct.rid k C (b.lTensor C t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add _ _ ha hb => simp [ha, hb]

theorem bidegree_eq_zero (i j : ℕ) (t : C ⊗[k] C)
    (ht : ∀ a ∈ ((J)^i : Ideal D), ∀ b ∈ ((J)^j : Ideal D), pair a.ofConv b.ofConv t = 0) :
    TensorProduct.map ((d).proj i) ((d).proj j) t = 0 := by
  have sep (x y : C) (h : ∀ f : C →ₗ[k] k, f x = f y) : x = y :=
    Module.eval_apply_injective k (LinearMap.ext h)
  apply FiniteDual.tensor_ext id id sep sep
  intro f g
  have hmap (u : C ⊗[k] C) :
      pair f g (TensorProduct.map ((d).proj i) ((d).proj j) u) =
        pair (f ∘ₗ (d).proj i) (g ∘ₗ (d).proj j) u := by
    induction u using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add _ _ ha hb => simp only [map_add, ha, hb]
  change pair f g _ = pair f g 0
  rw [map_zero, hmap, pair_map_right, LinearMap.comp_apply]
  suffices h : (d).proj i (TensorProduct.rid k C ((g ∘ₗ (d).proj j).lTensor C t)) = 0 by
    rw [h, map_zero]
  apply proj_eq_zero
  intro a ha
  rw [← pair_map_right, pair_map_left, LinearMap.comp_apply]
  have h : (d).proj j (TensorProduct.lid k C (a.ofConv.rTensor C t)) = 0 :=
    proj_eq_zero j _ fun b hb => (pair_map_left _ _ _).symm.trans (ht a ha b hb)
  rw [h, map_zero]

theorem comul_bidegree {n : ℕ} {x : C} (hx : x ∈ coalgebraCoradicalFiltration k C n)
    (i j : ℕ) (hij : n < i + j) :
    TensorProduct.map ((d).proj i) ((d).proj j) (comul x) = 0 := by
  apply bidegree_eq_zero
  intro a ha b hb
  rw [← Tannaka.pair_mul]
  apply (mem_coalgebraCoradicalFiltration k C n x).mp hx
  apply Ideal.pow_le_pow_right hij
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul ha hb

instance filteredCoalgebra (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] :
    (splitting k C).IsFilteredCoalgebra where
  comul_filtered := by
    intro n x hx
    rw [stage_eq] at hx
    rw [SplitGrading.mem_stage_iff]
    intro m h
    rw [SplitGrading.tensor_proj, SplitGrading.tensorProj, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun p hp => comul_bidegree hx _ _ ?_
    rw [Finset.mem_antidiagonal.mp hp]
    exact h

end CatLib.Coradical
