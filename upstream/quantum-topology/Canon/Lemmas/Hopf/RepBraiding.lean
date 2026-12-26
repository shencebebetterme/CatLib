/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The braiding of representations of a quasitriangular Hopf algebra and the action of a ribbon
element, for linear maps between the underlying modules.
-/
public import Canon.Lemmas.Hopf.FDRepSemisimple
public import Canon.Lemmas.Hopf.Ribbon
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # The braiding of representations and the twist, on underlying modules -/

open TensorProduct

namespace Hopf

section Algebra

variable {k A V W V' W' : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- The tensor product of two homomorphisms of representations commutes with the action of
every two-tensor. -/
theorem IsRepHom.map_comp_extTensorRep {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} {ρ' : A →ₐ[k] Module.End k V'}
    {σ' : A →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {h : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) (t : A ⊗[k] A) :
    TensorProduct.map f h ∘ₗ extTensorRep ρ σ t =
      extTensorRep ρ' σ' t ∘ₗ TensorProduct.map f h := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [extTensorRep_tmul, extTensorRep_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      hf a, hh b]
  | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The braiding `c : V ⊗ W → W ⊗ V` attached to a two-tensor `R = ∑ α ⊗ β` of an algebra `A`
and to representations of `A` on `V` and on `W`: the action of `R` followed by the flip,
`v ⊗ w ↦ ∑ β w ⊗ α v`. -/
noncomputable def braidMap (R : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R

/-- The braiding is additive in the two-tensor. -/
theorem braidMap_add (X Y : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    braidMap (X + Y) ρ σ = braidMap X ρ σ + braidMap Y ρ σ := by
  simp [braidMap, LinearMap.comp_add]

/-- The braiding of the zero tensor is zero. -/
theorem braidMap_zero (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    braidMap (0 : A ⊗[k] A) ρ σ = 0 := by
  simp [braidMap]

/-- The flip of `V ⊗ W` intertwines the action of the flip of a two-tensor on `V ⊗ W` with
the action of the two-tensor on `W ⊗ V`. -/
theorem comm_comp_extTensorRep_flip (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ (TensorProduct.comm k A A X) =
      extTensorRep σ ρ X ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    ext v w
    rfl

/-- The braiding is natural: it commutes with tensor products of homomorphisms of
representations. -/
theorem braidMap_natural (R : A ⊗[k] A) {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} {ρ' : A →ₐ[k] Module.End k V'}
    {σ' : A →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {h : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) :
    braidMap R ρ' σ' ∘ₗ TensorProduct.map f h = TensorProduct.map h f ∘ₗ braidMap R ρ σ := by
  have h1 : TensorProduct.map h f ∘ₗ (TensorProduct.comm k V W).toLinearMap =
      (TensorProduct.comm k V' W').toLinearMap ∘ₗ TensorProduct.map f h := by
    ext v w
    rfl
  rw [braidMap, braidMap, LinearMap.comp_assoc, ← hf.map_comp_extTensorRep hh R,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h1]

/-- The action of the inverse of an invertible two-tensor undoes the braiding on the
right. -/
theorem extTensorRep_inverse_comp_braidMap {R : A ⊗[k] A} (hR : IsUnit R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap) ∘ₗ
      braidMap R ρ σ = LinearMap.id := by
  have h1 : (TensorProduct.comm k V W).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k V W).toLinearMap = LinearMap.id := by
    ext v w
    rfl
  calc (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap) ∘ₗ
        braidMap R ρ σ
      = extTensorRep ρ σ (Ring.inverse R) ∘ₗ
          ((TensorProduct.comm k V W).symm.toLinearMap ∘ₗ
            (TensorProduct.comm k V W).toLinearMap) ∘ₗ extTensorRep ρ σ R := by
        simp only [braidMap, LinearMap.comp_assoc]
    _ = extTensorRep ρ σ (Ring.inverse R) * extTensorRep ρ σ R := by
        rw [h1, LinearMap.id_comp, Module.End.mul_eq_comp]
    _ = LinearMap.id := by
        rw [← map_mul, Ring.inverse_mul_cancel _ hR, map_one]
        rfl

/-- The action of the inverse of an invertible two-tensor undoes the braiding on the left. -/
theorem braidMap_comp_extTensorRep_inverse {R : A ⊗[k] A} (hR : IsUnit R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    braidMap R ρ σ ∘ₗ
      (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap) =
        LinearMap.id := by
  have h1 : (TensorProduct.comm k V W).toLinearMap ∘ₗ
      (TensorProduct.comm k V W).symm.toLinearMap = LinearMap.id := by
    ext v w
    rfl
  calc braidMap R ρ σ ∘ₗ
        (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap)
      = (TensorProduct.comm k V W).toLinearMap ∘ₗ
          (extTensorRep ρ σ R * extTensorRep ρ σ (Ring.inverse R)) ∘ₗ
            (TensorProduct.comm k V W).symm.toLinearMap := by
        simp only [braidMap, LinearMap.comp_assoc, Module.End.mul_eq_comp]
    _ = LinearMap.id := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hR, map_one]
        exact h1

end Algebra

section Quasitriangular

variable {k A U V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The braiding attached to a universal R-matrix is a homomorphism of representations from
`V ⊗ W` to `W ⊗ V`.  This is where `R Δ(x) = Δᵒᵖ(x) R` is used. -/
theorem isRepHom_braidMap {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    IsRepHom (tensorRep ρ σ) (tensorRep σ ρ) (braidMap R ρ σ) := by
  intro a
  change ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R) ∘ₗ
    extTensorRep ρ σ (Coalgebra.comul a) =
      extTensorRep σ ρ (Coalgebra.comul a) ∘ₗ
        ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R)
  rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, hR.mul_comul, map_mul,
    Module.End.mul_eq_comp, ← LinearMap.comp_assoc, comm_comp_extTensorRep_flip,
    LinearMap.comp_assoc]

/-- The composite `(c_{U,W} ⊗ id) ∘ (id ⊗ c_{V,W})` of braidings attached to two-tensors `X`
and `Y` is the action of `X₁₃ Y₂₃` on `(U ⊗ V) ⊗ W` followed by the flip. -/
theorem braidMap_rTensor_comp_lTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A) :
    (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (braidMap X ρ τ).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (braidMap Y σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap =
      (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (leg13 k X * leg23 k Y) := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [leg13, leg23, braidMap, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The composite `(id ⊗ c_{U,W}) ∘ (c_{U,V} ⊗ id)` of braidings attached to two-tensors `X`
and `Y` is the action of `X₁₃ Y₁₂` on `U ⊗ (V ⊗ W)` followed by the flip. -/
theorem braidMap_lTensor_comp_rTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A) :
    (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (braidMap X ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (braidMap Y ρ σ).rTensor W ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap =
      (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ
        extTensorRep ρ (extTensorRep σ τ)
          (Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeRight X *
            Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeLeft Y) := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [braidMap, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The first hexagon identity for the braiding of representations:
`c_{U ⊗ V, W} = (c_{U,W} ⊗ id_V) ∘ (id_U ⊗ c_{V,W})`, up to the associativity isomorphisms.
This is the meaning of `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem braidMap_tensorRep_left {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    braidMap R (tensorRep ρ σ) τ =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (braidMap R ρ τ).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (braidMap R σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap := by
  have key : ∀ X : A ⊗[k] A, extTensorRep (tensorRep ρ σ) τ X =
      extTensorRep (extTensorRep ρ σ) τ
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) X) := by
    intro X
    induction X using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  have h : leg13 k R * leg23 k R =
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) R :=
    hR.map_comulAlgHom_id.symm
  rw [braidMap_rTensor_comp_lTensor, h, ← key]
  rfl

/-- The second hexagon identity for the braiding of representations:
`c_{U, V ⊗ W} = (id_V ⊗ c_{U,W}) ∘ (c_{U,V} ⊗ id_W)`, up to the associativity isomorphisms.
This is the meaning of `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem braidMap_tensorRep_right {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    braidMap R ρ (tensorRep σ τ) =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (braidMap R ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (braidMap R ρ σ).rTensor W ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap := by
  have key : ∀ X : A ⊗[k] A, extTensorRep ρ (tensorRep σ τ) X =
      extTensorRep ρ (extTensorRep σ τ)
        (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) X) := by
    intro X
    induction X using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  rw [braidMap_lTensor_comp_rTensor, ← hR.map_id_comulAlgHom, ← key]
  rfl

end Quasitriangular

end Hopf
