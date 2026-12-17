/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:56:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.SmashCoproduct
public import CatLib.HopfAlgebra.Radford.ModuleAlgebra
public import CatLib.HopfAlgebra.YetterDrinfeld.BraidedHopfAlgebra

/-! # Braided multiplicativity of the Radford coproduct

In the middle two tensor factors use the left-left crossing
`x ⊗ y ↦ ∑ (x₋₁ • y) ⊗ x₀`. The resulting product on B ⊗ B
makes the Radford coproduct multiplicative (EGNO 8.25.3).
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "B" => rangeAlgebra i π split
local notation "q" => LinearMap.rangeRestrict (projection i π)

/-- The crossing of two coinvariants arising in the braided product. -/
def cross (x y : B) : B ⊗[k] B :=
  YetterDrinfeld.crossingOnVectors k K (projectedCoaction i π) (action i π split) x y

private def removeCounit : K ⊗[k] B →ₗ[k] B :=
  (TensorProduct.lid k B).toLinearMap ∘ₗ (counit (R := k)).rTensor B

private theorem removeCounit_coaction (b : B) :
    removeCounit i π split (projectedCoaction i π b) = b := by
  have eq := LinearMap.congr_fun (leftCoaction i π split).counit b
  change (counit (R := k)).rTensor B (projectedCoaction i π b) = 1 ⊗ₜ[k] b at eq
  change TensorProduct.lid k B ((counit (R := k)).rTensor B (projectedCoaction i π b)) = b
  rw [eq, TensorProduct.lid_tmul, one_smul]

private theorem project_normal_product (b c : B) (h l : K) :
    (q) ((b.val * i h) * (c.val * i l)) =
      counit (R := k) l • (b * (show B from action i π split h c)) := by
  apply Subtype.ext
  change projection i π ((b.val * i h) * (c.val * i l)) = _
  rw [← mul_assoc, projection_mul_inclusion i π split, mul_assoc b.val]
  exact congrArg (fun z : B => (counit (R := k) l • z).val)
    (projection_coinvariant_mul i π split b (i h * c.val))

private theorem project_insert_mul (b d : B) (t u : K ⊗[k] B) :
    TensorProduct.map (q) (q) (insertCoefficient i π (b ⊗ₜ[k] t) * insertCoefficient i π (d ⊗ₜ[k] u)) =
    TensorProduct.map ((LinearMap.mulLeft k b) ∘ₗ ((action i π split).toLinearMap.flip d))
      (LinearMap.mulRight k (removeCounit i π split u)) t := by
  induction t with
  | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
  | tmul h z =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    induction u with
    | add u v hu hv => simp only [tmul_add, map_add, mul_add, hu, hv]
    | tmul l w =>
      rw [insertCoefficient_tmul, insertCoefficient_tmul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        project_normal_product i π split, show z.val * w.val = (z * w).val by rfl,
        show (q) ((z * w).val) = (z * w : B) from project_coinvariant i π split (z * w)]
      change (counit (R := k) l • (b * moduleAction i π split h d)) ⊗ₜ[k] (z * w) =
        (b * moduleAction i π split h d) ⊗ₜ[k] (z * (counit (R := k) l • w))
      rw [Algebra.mul_smul_comm, smul_tmul, tmul_smul]

/-- Multiply two terms of the coproduct with the Yetter–Drinfeld crossing
inserted between the middle two factors. -/
def braidedProductTerm (b c d e : B) : B ⊗[k] B :=
  TensorProduct.map (LinearMap.mulLeft k b) (LinearMap.mulRight k e) (cross i π split c d)

private theorem expand_comul (x : B) {ι : Type*} :
    letI : Coalgebra k B := coalgebra i π split
    ∀ (v : Repr k x ι), comul (R := k) x.val = ∑ j ∈ v.index, insertCoefficient i π
      (v.left j ⊗ₜ[k] projectedCoaction i π (v.right j)) := by
  let : Coalgebra k B := coalgebra i π split
  intro v
  rw [comul_coinvariant i π split]
  change insertCoefficient i π ((projectedCoaction i π).lTensor B (comul x)) = _
  rw [← v.eq, map_sum, map_sum]
  rfl

/-- The Radford coproduct is an algebra map for the braided tensor product.
The formula holds for every pair of finite expansions of the projected coproducts. -/
theorem projectedComul_mul (b c : B) :
    letI : Coalgebra k B := coalgebra i π split
    ∀ {ι κ : Type*} (r : Repr k b ι) (s : Repr k c κ),
      comul (R := k) (b * c) = ∑ m ∈ r.index, ∑ n ∈ s.index,
        braidedProductTerm i π split (r.left m) (r.right m) (s.left n) (s.right n) := by
  let : Coalgebra k B := coalgebra i π split
  intro ι κ r s
  change TensorProduct.map (q) (q) (comul (b.val * c.val)) = _
  rw [Bialgebra.comul_mul, expand_comul i π split b r, expand_comul i π split c s, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [project_insert_mul i π split, removeCounit_coaction]
  unfold braidedProductTerm cross YetterDrinfeld.crossingOnVectors
  generalize projectedCoaction i π (r.right m) = t
  induction t with
  | tmul x y => rfl
  | add u v hu hv => simp only [map_add, hu, hv]

end CatLib.RadfordBiproduct

