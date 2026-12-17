/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:09:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Projection
public import CatLib.HopfAlgebra.AntipodeComultiplication

/-! # Coinvariants and the linear Radford decomposition -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K) (split : ∀ h : K, π (i h) = h)

/-- The right K-coaction on A obtained by projecting the second leg. -/
def coaction : A →ₐ[k] A ⊗[k] K :=
  (Algebra.TensorProduct.map (AlgHom.id k A) π.toAlgHom).comp (Bialgebra.comulAlgHom k A)

theorem coaction_apply (a : A) :
    coaction π a = TensorProduct.map LinearMap.id π.toLinearMap (comul a) := rfl

include split in
theorem coaction_inclusion (h : K) :
    coaction π (i h) = TensorProduct.map i.toLinearMap LinearMap.id (comul h) := by
  rw [coaction_apply, ← CoalgHomClass.map_comp_comul_apply]
  generalize comul (R := k) h = t
  induction t with
  | tmul a b => change i a ⊗ₜ[k] π (i b) = i a ⊗ₜ[k] b; rw [split]
  | add a b ha hb => simp only [map_add, ha, hb]

include split in
/-- The image of the Radford projection consists of coinvariants. The two
middle factors in the convolution expansion cancel by the antipode law. -/
theorem coaction_projection (a : A) :
    coaction π (projection i π a) = projection i π a ⊗ₜ[k] 1 := by
  let L := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] K).convPostcomp (C := A)
  let R := (Algebra.TensorProduct.includeRight : K →ₐ[k] A ⊗[k] K).convPostcomp (C := A)
  let D := (coaction π).convPostcomp (C := A)
  let pre := π.toCoalgHom.convPrecomp (A := K)
  let idA := toConv (LinearMap.id : A →ₗ[k] A)
  let idK := toConv (LinearMap.id : K →ₗ[k] K)
  let S := toConv (antipode k (A := K))
  let aux := i.toAlgHom.convPostcomp (pre S)
  have delta : D idA = L idA * R (pre idK) := by
    ext x
    rw [(ℛ k x).convMul_apply]
    change coaction π x = ∑ j ∈ _, (_ ⊗ₜ[k] (1 : K)) * ((1 : A) ⊗ₜ[k] _)
    rw [coaction_apply, ← (ℛ k x).eq, map_sum]
    simp [pre, idK, idA, Algebra.TensorProduct.tmul_mul_tmul]
  have rev : D aux = R (pre S) * L aux := by
    ext x
    let r := ℛ k x
    rw [r.convMul_apply]
    change coaction π (i (antipode k (π x))) = ∑ j ∈ r.index,
      ((1 : A) ⊗ₜ[k] antipode k (π (r.left j))) * (i (antipode k (π (r.right j))) ⊗ₜ[k] 1)
    have hs := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := K)) (π x)
    change comul (antipode k (π x)) = TensorProduct.map _ _ (TensorProduct.comm k K K (comul (π x))) at hs
    rw [coaction_inclusion i π split, hs, ← (r.induced π).eq, map_sum, map_sum, map_sum]
    simp [Repr.induced_index, Repr.induced_left, Repr.induced_right, Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  have mid : R (pre idK) * R (pre S) = 1 := by
    rw [← map_mul, ← map_mul, LinearMap.id_mul_antipode, map_one, map_one]
  have all : D (idA * aux) = L (idA * aux) := by
    rw [map_mul, delta, rev, mul_assoc, ← mul_assoc (R (pre idK)), mid, one_mul, map_mul]
  exact congrArg (fun f => f.ofConv a) all

/-- Multiply by the antipode of the right coaction coefficient via the section. -/
def removeRight : A ⊗[k] K →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (i.toLinearMap ∘ₗ antipode k)

theorem removeRight_coaction (a : A) : removeRight i (coaction π a) = projection i π a := by
  rw [coaction_apply]
  change (LinearMap.mul' k A) (TensorProduct.map _ _ (TensorProduct.map _ _ (comul a))) =
    (LinearMap.mul' k A) (TensorProduct.map _ _ (comul a))
  generalize comul (R := k) a = t
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A coinvariant is fixed by the Radford projection. -/
theorem projection_of_coinvariant {a : A} (ha : coaction π a = a ⊗ₜ[k] 1) :
    projection i π a = a := by
  rw [← removeRight_coaction i π, ha]
  change a * i (antipode k (1 : K)) = a
  rw [antipode_one, map_one, mul_one]

include split in
/-- Coinvariants are exactly the image, including in infinite dimensions. -/
theorem mem_range_iff_coaction (a : A) :
    a ∈ (projection i π).range ↔ coaction π a = a ⊗ₜ[k] 1 :=
  ⟨fun ⟨x, hx⟩ => hx ▸ coaction_projection i π split x,
    fun h => ⟨a, projection_of_coinvariant i π h⟩⟩

end CatLib.RadfordBiproduct

