/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal endomorphisms of the underlying space and of the identity functor of comodules.
-/
public import CatLib.HopfAlgebra.Comodule.Monoidal
public import CatLib.HopfAlgebra.Comodule.Tannaka.NaturalEndomorphism
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.RingTheory.Bialgebra.Convolution

@[expose] public section
/-! # Points and central points from monoidal endomorphisms -/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The coefficient of a tensor product of functionals is the product of the coefficients. -/
theorem coeffMap_tensor (M N : FDComod k A) (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (v : M) (w : N) :
    coeffMap (tensorObj M N) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) (v ⊗ₜ[k] w) =
      coeffMap M ξ v * coeffMap N ζ w := by
  rw [coeffMap_apply, coeffMap_apply, coeffMap_apply]
  change TensorProduct.lid k A ((LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ).rTensor A
    (mulTensor k M N A (M.coact v ⊗ₜ[k] N.coact w))) = _
  generalize M.coact v = s
  generalize N.coact w = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul n b => simp [smul_smul, mul_comm]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]

/-- A multiplicative functional acts on a tensor product factor by factor. -/
theorem act_tensor (χ : A →ₐ[k] k) (M N : FDComod k A) :
    act χ.toLinearMap (tensorObj M N) =
      TensorProduct.map (act χ.toLinearMap M) (act χ.toLinearMap N) := by
  refine TensorProduct.ext' fun v w => ?_
  rw [act_apply, TensorProduct.map_tmul, act_apply, act_apply]
  change TensorProduct.rid k (M ⊗[k] N) (χ.toLinearMap.lTensor (M ⊗[k] N)
    (mulTensor k M N A (M.coact v ⊗ₜ[k] N.coact w))) = _
  generalize M.coact v = s
  generalize N.coact w = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul n b => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- A unital functional acts trivially on the unit comodule. -/
theorem act_unit (χ : A →ₐ[k] k) : act χ.toLinearMap (unitObj k A) = LinearMap.id := by
  ext
  rw [act_apply]
  simp [unitObj]

/-- A natural family of endomorphisms of the underlying spaces that is compatible with tensor
products and is the identity on the unit comodule is the action of a point. -/
theorem exists_algHom_of_monoidal (η : ∀ M : FDComod k A, M →ₗ[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      Hom.toLinearMap f ∘ₗ η M = η N ∘ₗ Hom.toLinearMap f)
    (htensor : ∀ M N : FDComod k A, η (tensorObj M N) = TensorProduct.map (η M) (η N))
    (hunit : η (unitObj k A) = LinearMap.id) :
    ∃ χ : A →ₐ[k] k, ∀ M, η M = act χ.toLinearMap M := by
  obtain ⟨φ, hφ⟩ := exists_act_eq η hη
  have h1 : φ 1 = 1 := by
    have h := LinearMap.congr_fun ((hφ _).symm.trans hunit) (1 : k)
    rw [act_apply] at h
    simpa [unitObj] using h
  have hmul : ∀ a b : A, φ (a * b) = φ a * φ b := by
    intro a b
    obtain ⟨x, hx⟩ := exists_regularSubIncl_eq (orbitSpan a)
      (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw) (self_mem_orbitSpan a)
    obtain ⟨y, hy⟩ := exists_regularSubIncl_eq (orbitSpan b)
      (fun φ _ hw => regAct_mem_orbitSpan (k := k) b φ hw) (self_mem_orbitSpan b)
    rw [← hx, ← hy]
    simp only [← coeffMap_counit_comp]
    rw [← coeffMap_tensor, ← apply_act, ← apply_act, ← apply_act, ← hφ, ← hφ, ← hφ, htensor]
    simp
  exact ⟨AlgHom.ofLinearMap φ h1 hmul, hφ⟩

end FDComod
