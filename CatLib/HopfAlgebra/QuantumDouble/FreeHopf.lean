/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:26:07 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.FreeHopfBialgebra
public import CatLib.HopfAlgebra.Transport

/-! # The free product of Hopf algebras

The antipodes of the factors extend as an algebra homomorphism to the
opposite free product. Mathlib's generator criterion then proves both
convolution identities on the whole algebra. This supplies the source
of the Hopf presentation in EGNO 7.14.8(ii).
-/

@[expose] public section
noncomputable section
namespace CatLib.OrderedPresentation

open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v

/-- The two factors together generate the underlying algebra. -/
theorem adjoin_factors (k A B : Type u) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] :
    Algebra.adjoin k (Set.range (inl k A B) ∪ Set.range (inr k A B)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using free_induction with
  | left a => exact Algebra.subset_adjoin (Or.inl (Set.mem_range_self a))
  | right b => exact Algebra.subset_adjoin (Or.inr (Set.mem_range_self b))
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => exact Subalgebra.mul_mem _ hx hy

/-- A linear map agreeing with the antipode along a bialgebra map satisfies
both antipode identities on its image. -/
theorem antipode_factor {k D E : Type*} [CommSemiring k] [Semiring D] [HopfAlgebra k D]
    [Semiring E] [Bialgebra k E] (S : E →ₗ[k] E) (i : D →ₐc[k] E)
    (h : ∀ a, S (i a) = i (antipode k a)) (a : D) :
    LinearMap.mul' k E (S.rTensor E (comul (R := k) (i a))) =
        algebraMap k E (counit (R := k) (i a)) ∧
      LinearMap.mul' k E (S.lTensor E (comul (R := k) (i a))) =
        algebraMap k E (counit (R := k) (i a)) := by
  let r := ℛ k a
  have e : comul (R := k) (i a) = ∑ j ∈ r.index, i (r.left j) ⊗ₜ[k] i (r.right j) := by
    rw [← CoalgHomClass.map_comp_comul_apply, ← r.eq, map_sum]
    exact Finset.sum_congr rfl fun j _ => rfl
  rw [e, CoalgHomClass.counit_comp_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, h]
  constructor
  · rw [← i.toAlgHom.commutes, ← sum_antipode_mul_eq_algebraMap_counit r, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul i _ _).symm
  · rw [← i.toAlgHom.commutes, ← sum_mul_antipode_eq_algebraMap_counit r, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul i _ _).symm

variable (k A B : Type u) [CommRing k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
local notation "U" => free k A B
local notation "i₁" => inl k A B
local notation "i₂" => inr k A B

/-- The antipode reverses products and restricts to the antipode of each factor. -/
def freeAntipode : U →ₐ[k] Uᵐᵒᵖ :=
  freeLift ((AlgHom.op i₁).comp (antipodeAlgHomOp k A))
    ((AlgHom.op i₂).comp (antipodeAlgHomOp k B))

theorem freeAntipode_inl (a : A) :
    freeAntipode k A B (i₁ a) = MulOpposite.op (i₁ (antipode k a)) :=
  freeLift_inl _ _ a

theorem freeAntipode_inr (b : B) :
    freeAntipode k A B (i₂ b) = MulOpposite.op (i₂ (antipode k b)) :=
  freeLift_inr _ _ b

/-- The antipodes on the factors give a Hopf algebra on their free product. -/
instance freeHopfAlgebra : HopfAlgebra k U := by
  let S := (MulOpposite.opLinearEquiv k (M := U)).symm.toLinearMap ∘ₗ
    (freeAntipode k A B).toLinearMap
  have left := antipode_factor S (inlBialgHom k A B)
    (fun a => congrArg MulOpposite.unop (freeAntipode_inl k A B a))
  have right := antipode_factor S (inrBialgHom k A B)
    (fun b => congrArg MulOpposite.unop (freeAntipode_inr k A B b))
  refine HopfAlgebra.ofAntipodeOfAdjoin (freeAntipode k A B) (adjoin_factors k A B) ?_ ?_
  · rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact (left a).1
    · exact (right b).1
  · rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact (left a).2
    · exact (right b).2

@[simp] theorem antipode_inl (a : A) : antipode k (i₁ a) = i₁ (antipode k a) :=
  antipode_bialgHom (inlBialgHom k A B) a

@[simp] theorem antipode_inr (b : B) : antipode k (i₂ b) = i₂ (antipode k b) :=
  antipode_bialgHom (inrBialgHom k A B) b

variable {k A B} {E : Type v} [Semiring E] [HopfAlgebra k E]

/-- The universal lift of bialgebra maps is automatically a Hopf algebra map. -/
theorem antipode_freeLift (f : A →ₐc[k] E) (g : B →ₐc[k] E) (x : U) :
    antipode k (freeLift f.toAlgHom g.toAlgHom x) =
      freeLift f.toAlgHom g.toAlgHom (antipode k x) :=
  antipode_bialgHom (freeLiftBialgHom f g) x

end CatLib.OrderedPresentation
