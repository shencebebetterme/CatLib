/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:38:06 +08:00
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Closing a tensor factor of a linear map -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Module
open scoped TensorProduct

universe u
variable (k X W : Type u) [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def slice (p : Dual k W) : X ⊗[k] W →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap ∘ₗ p.lTensor X

omit [FiniteDimensional k W] in
@[simp] theorem slice_pure (p : Dual k W) (x : X) (w : W) :
    slice k X W p (x ⊗ₜ[k] w) = p w • x := rfl

/-- The vector-valued trace of a linear map W → X ⊗ W. -/
def close : (W →ₗ[k] X ⊗[k] W) →ₗ[k] X :=
  let B := Basis.ofVectorSpace k W
  ∑ i, slice k X W (B.coord i) ∘ₗ (LinearMap.applyₗ (R := k) (M₂ := X ⊗[k] W) (B i))

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional k W] in
private theorem rank_one (b : Basis ι k W) (p : Dual k W) (x : X) (w : W) :
    ∑ i, slice k X W (b.coord i) (p (b i) • (x ⊗ₜ[k] w)) = p w • x := by
  have e := congrArg p (b.sum_repr w)
  simp only [map_sum, map_smul, smul_eq_mul] at e
  simp only [map_smul, slice_pure, Basis.coord_apply, smul_smul, mul_comm (p _), ← Finset.sum_smul, e]

theorem close_basis (b : Basis ι k W) (A : W →ₗ[k] X ⊗[k] W) :
    close k X W A = ∑ i, slice k X W (b.coord i) (A (b i)) := by
  obtain ⟨t,rfl⟩ := (dualTensorHomEquiv k W (X ⊗[k] W)).surjective A
  induction t with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Finset.sum_add_distrib]
  | tmul p t =>
    induction t with
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ha, hb, Finset.sum_add_distrib]
    | tmul x w =>
      simp only [close, LinearMap.sum_apply, LinearMap.comp_apply, dualTensorHomEquiv_tmul]
      exact (rank_one k X W (Basis.ofVectorSpace k W) p x w).trans
        (rank_one k X W b p x w).symm

variable [FiniteDimensional k X]

omit [Fintype ι] [FiniteDimensional k X] [FiniteDimensional k W] in
private theorem slice_pair (b : Basis ι k X) {κ : Type*} (c : Basis κ k W)
    (i : ι) (j : κ) (x : X) (t : X ⊗[k] W) :
    slice k X _ ((b.tensorProduct c).coord (i,j)) (x ⊗ₜ[k] t) =
      (b.coord i (slice k X W (c.coord j) t)) • x := by
  induction t with
  | tmul => simp [Basis.tensorProduct_repr_tmul_apply]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, add_smul]

/-- Closing one more strand composes with its operator. -/
theorem close_step (M : Module.End k X) (A : W →ₗ[k] X ⊗[k] W) :
    close k X (X ⊗[k] W) (TensorProduct.map M A) = M (close k X W A) := by
  let b := Basis.ofVectorSpace k X
  let c := Basis.ofVectorSpace k W
  rw [close_basis _ _ _ (b.tensorProduct c), close_basis _ _ _ c, Fintype.sum_prod_type,
    Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Basis.tensorProduct_apply, TensorProduct.map_tmul, slice_pair]
  simpa only [map_sum, map_smul, Basis.coord_apply] using
    congrArg M (b.sum_repr (slice k X W (c.coord j) (A (c j))))

omit [FiniteDimensional k X] in
theorem close_unit (A : k →ₗ[k] X ⊗[k] k) :
    close k X k A = TensorProduct.rid k X (A 1) := by
  rw [close_basis _ _ _ (Basis.singleton Unit k)]
  simp only [Fintype.sum_unique, Basis.singleton_apply]
  generalize A 1 = t
  induction t with
  | tmul => simp
  | add s t hs ht => simp only [map_add, hs, ht]

end CatLib.HopfIndicator
