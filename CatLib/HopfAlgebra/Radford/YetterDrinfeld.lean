/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:46:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.LeftCoaction
public import CatLib.HopfAlgebra.Radford.Multiplication
public import CatLib.HopfAlgebra.YetterDrinfeld.Compatible

/-! # Yetter–Drinfeld compatibility of the Radford coinvariants (EGNO 8.25.3)

The two sides of the antipode-free compatibility equation are obtained by applying
the coproduct to the same product in the original algebra, in the two normal orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap

variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)

local notation "B" => LinearMap.range (projection i π)
local notation "q" => LinearMap.rangeRestrict (projection i π)

/-- Extension of the left coaction from the coinvariants to the whole algebra. -/
def coefficient : A →ₗ[k] K ⊗[k] B := TensorProduct.map π.toLinearMap (q) ∘ₗ comul

private theorem toLinear_apply (a : A) : π.toLinearMap a = π a := rfl

include split in
theorem coefficient_mul_inclusion (a : A) (h : K) :
    coefficient i π (a * i h) = (LinearMap.mulRight k h).rTensor B (coefficient i π a) := by
  let r := ℛ k a
  let s := ℛ k h
  have proj (x : A) (l : K) : (q) (x * i l) = counit (R := k) l • (q) x :=
    Subtype.ext (projection_mul_inclusion i π split x l)
  have counit_sum : ∑ j ∈ s.index, counit (R := k) (s.right j) • s.left j = h := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid k K) (sum_tmul_counit_eq s)
  change TensorProduct.map π.toLinearMap (q) (comul (a * i h)) =
    (LinearMap.mulRight k h).rTensor B (TensorProduct.map π.toLinearMap (q) (comul a))
  rw [← (r.mul (s.induced i)).eq, ← r.eq, map_sum, map_sum, map_sum]
  simp only [Repr.mul_index, Repr.induced_index, Repr.mul_left, Repr.induced_left, Repr.mul_right,
    Repr.induced_right, Function.comp_apply, Finset.sum_product, TensorProduct.map_tmul,
    toLinear_apply, map_mul π, split, proj, LinearMap.rTensor_tmul, LinearMap.mulRight_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  let L := (TensorProduct.mk k K B).flip ((q) (r.right j)) ∘ₗ LinearMap.mulLeft k (π (r.left j))
  change ∑ l ∈ s.index, _ = L h
  refine Eq.trans ?_ (congrArg L counit_sum)
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul]
  exact tmul_smul _ _ _

theorem coefficient_inclusion_mul (h : K) {ι : Type*} (s : Repr k h ι) (a : A) :
    coefficient i π (i h * a) = ∑ j ∈ s.index,
      TensorProduct.map (LinearMap.mulLeft k (s.left j)) (action i π split (s.right j))
        (coefficient i π a) := by
  let r := ℛ k a
  have proj (l : K) (x : A) : (q) (i l * x) = action i π split l ((q) x) :=
    Subtype.ext (projection_mul_projection i π split (i l) x).symm
  change TensorProduct.map π.toLinearMap (q) (comul (i h * a)) = ∑ j ∈ s.index,
    TensorProduct.map (LinearMap.mulLeft k (s.left j)) (action i π split (s.right j))
      (TensorProduct.map π.toLinearMap (q) (comul a))
  rw [← ((s.induced i).mul r).eq, ← r.eq, map_sum, map_sum]
  simp only [Repr.mul_index, Repr.induced_index, Repr.mul_left, Repr.induced_left, Repr.mul_right,
    Repr.induced_right, Function.comp_apply, Finset.sum_product, map_sum, TensorProduct.map_tmul,
    toLinear_apply, map_mul π, split, proj, LinearMap.mulLeft_apply]

/-- The Radford action and coaction satisfy EGNO's left-left Yetter–Drinfeld condition. -/
theorem compatible :
    YetterDrinfeld.Compatible k K (leftCoaction i π split).coact (action i π split) := by
  apply (YetterDrinfeld.compatible_iff ..).mpr
  intro b
  ext1 h
  let s := ℛ k h
  rw [YetterDrinfeld.lhs_apply _ _ _ _ _ _ s, YetterDrinfeld.rhs_apply _ _ _ _ _ _ s]
  calc
    _ = ∑ j ∈ s.index, coefficient i π ((action i π split (s.left j) b).val * i (s.right j)) :=
      Finset.sum_congr rfl fun j _ => (coefficient_mul_inclusion i π split _ _).symm
    _ = coefficient i π (i h * b.val) := by rw [cross_relation i π split h s b, map_sum]
    _ = _ := coefficient_inclusion_mul i π split h s b.val

end CatLib.RadfordBiproduct

