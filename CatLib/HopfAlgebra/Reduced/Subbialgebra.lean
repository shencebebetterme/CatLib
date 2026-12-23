/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:22:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Reduced.FiniteType
public import Mathlib.RingTheory.Flat.Basic

/-! # Restricting a bialgebra structure to a coproduct-stable subalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfReduction
open Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type*} [Field k]

section
variable {A H : Type u} [Ring A] [Algebra k A] [Ring H] [Bialgebra k H]

/-- Restrict a coproduct through an injective algebra homomorphism. -/
@[instance_reducible] def restrictBialgebra (j : A →ₐ[k] H) (hj : Function.Injective j)
    (d : A →ₐ[k] A ⊗[k] A)
    (hd : ∀ a, TensorProduct.map j.toLinearMap j.toLinearMap (d a) = comul (j a)) :
    Bialgebra k A := by
  let i := j.toLinearMap
  let c := (Bialgebra.counitAlgHom k H).comp j
  have hi : Function.Injective i := hj
  have h2 := TensorProduct.map_injective_of_flat_flat i i hi hi
  have he : TensorProduct.map i i ∘ₗ d.toLinearMap = comul ∘ₗ i := LinearMap.ext hd
  refine Bialgebra.ofAlgHom d c ?_ ?_ ?_
  · apply AlgHom.ext
    intro a
    apply TensorProduct.map_injective_of_flat_flat i _ hi h2
    change TensorProduct.map i (TensorProduct.map i i)
      (TensorProduct.assoc k A A A (d.toLinearMap.rTensor A (d a))) =
        TensorProduct.map i (TensorProduct.map i i) (d.toLinearMap.lTensor A (d a))
    rw [TensorProduct.map_map_assoc, LinearMap.rTensor, LinearMap.lTensor,
      TensorProduct.map_map, TensorProduct.map_map, he, LinearMap.comp_id]
    have h := coassoc_apply (R := k) (j a)
    rw [← hd, LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, TensorProduct.map_map,
      LinearMap.id_comp] at h
    exact h
  · apply AlgHom.ext
    intro a
    apply TensorProduct.map_injective_of_flat_flat (LinearMap.id : k →ₗ[k] k) i
      Function.injective_id hi
    change TensorProduct.map LinearMap.id i (c.toLinearMap.rTensor A (d a)) =
      TensorProduct.map LinearMap.id i ((1 : k) ⊗ₜ[k] a)
    rw [TensorProduct.map_tmul, LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id]
    have h := rTensor_counit_comul (R := k) (j a)
    rw [← hd, LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp] at h
    exact h
  · apply AlgHom.ext
    intro a
    apply TensorProduct.map_injective_of_flat_flat i (LinearMap.id : k →ₗ[k] k)
      hi Function.injective_id
    change TensorProduct.map i LinearMap.id (c.toLinearMap.lTensor A (d a)) =
      TensorProduct.map i LinearMap.id (a ⊗ₜ[k] (1 : k))
    rw [TensorProduct.map_tmul, LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id]
    have h := lTensor_counit_comul (R := k) (j a)
    rw [← hd, LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp] at h
    exact h

end

variable {H : Type u} [CommRing H] [Bialgebra k H]

variable (k) in
/-- Every element of a commutative bialgebra lies in a finite-type subbialgebra.
There is no hypothesis on the dimension of the ambient bialgebra. -/
theorem exists_finiteType_subbialgebra (x : H) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Bialgebra k A) (_ : Algebra.FiniteType k A)
      (j : A →ₐc[k] H), Function.Injective j ∧ x ∈ Set.range j := by
  obtain ⟨B, hf, hx, h⟩ := exists_stable_finiteType k x
  let L := Algebra.TensorProduct.map B.val B.val
  have inj : Function.Injective L := TensorProduct.map_injective_of_flat_flat
    B.val.toLinearMap B.val.toLinearMap Subtype.val_injective Subtype.val_injective
  let e := AlgEquiv.ofInjective L inj
  let g := ((Bialgebra.comulAlgHom k H).comp B.val).codRestrict L.range h
  let d := e.symm.toAlgHom.comp g
  have hd (a : B) : TensorProduct.map B.val.toLinearMap B.val.toLinearMap (d a) =
      comul (B.val a) := congrArg Subtype.val (e.apply_symm_apply (g a))
  let := restrictBialgebra B.val Subtype.val_injective d hd
  let j : B →ₐc[k] H := BialgHom.ofAlgHom B.val rfl (AlgHom.ext hd)
  exact ⟨B, inferInstance, inferInstance, hf, j, Subtype.val_injective, ⟨x, hx⟩, rfl⟩

end CatLib.HopfReduction
