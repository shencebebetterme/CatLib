/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:52:17 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.TensorAction

/-! # Growth of maps into a regular left coideal module -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {K : Subalgebra k H} (c : Stable K.toSubmodule)
local notation "ι₀" => K.val.toLinearMap
local notation "δ₀" => coaction c

open CategoryTheory MonoidalCategory Limits FiniteModuleRep
local notation "D" => FiniteModuleRep k K
local notation "Q" => regular k K
local notation "L" => regular k H
local notation "U" => FiniteModuleRep.forget k K
local notation "F₀" => product c (L)


variable (X : FiniteModuleRep k H)
local notation "Xᵣ" => inverseDual (finite_antipode_bijective k H) X
local notation "s₀" => LinearEquiv.toLinearMap (HasBijectiveAntipode.inverse (finite_antipode_bijective k H))
local notation "b₀" => Module.finBasis k X.V
local notation "n₀" => Module.finrank k X.V

theorem component_dual (φ : Module.Dual k X.V) (v : X.V) (x : K) :
    (component c X φ).hom.hom (v ⊗ₜ[k] x) =
      slice (Module.evalEquiv k X.V v) (twist c (Xᵣ) (φ ⊗ₜ[k] x)) := by
  change slice φ (transform c X (s₀) (v ⊗ₜ[k] x)) =
    slice _ (transform c (Xᵣ) LinearMap.id (φ ⊗ₜ[k] x))
  rw [transform_apply,transform_apply]
  generalize (δ₀) x = t
  induction t with
  | tmul a d => rfl
  | add a d ha hd => simp only [map_add,ha,hd]

variable (Y : FiniteModuleRep k K)

def combine : (Fin (n₀) → (Y ⟶ (Q))) →ₗ[k] (product c X Y ⟶ (Q)) where
  toFun f := ∑ i, productMap c X (f i) ≫ component c X ((b₀).coord i)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : productMap c X ((f + g) i) = productMap c X (f i) + productMap c X (g i) := by
      apply hom_ext
      exact MonoidalPreadditive.tensor_add _ _ _
    rw [h,Preadditive.add_comp]
  map_smul' r f := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : productMap c X ((r • f) i) = r • productMap c X (f i) := by
      apply hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro v w
      exact TensorProduct.tmul_smul (R := k) r v ((f i).hom.hom w)
    rw [h,Linear.smul_comp]

theorem growth : (n₀) * Module.finrank k (Y ⟶ (Q)) ≤
    Module.finrank k (product c X Y ⟶ (Q)) := by
  have inj : Function.Injective (combine c X Y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have w (y : Y.V) : ∑ i, (b₀).coord i ⊗ₜ[k] (f i).hom.hom y = 0 := by
      apply (twist c (Xᵣ)).injective
      rw [map_zero]
      apply slice_ext
      intro φ
      obtain ⟨v,rfl⟩ := (Module.evalEquiv k X.V).surjective φ
      let ev : (product c X Y ⟶ (Q)) →ₗ[k] K :=
        { toFun := fun a => a.hom.hom (v ⊗ₜ[k] y)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h := congrArg ev hf
      change ev (∑ i, productMap c X (f i) ≫ component c X ((b₀).coord i)) = ev 0 at h
      rw [map_sum,map_zero] at h
      rw [map_sum,map_sum,map_zero,← h]
      apply Finset.sum_congr rfl
      intro i _
      exact (component_dual c X _ v ((f i).hom.hom y)).symm
    funext j
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    have h := congrArg (slice (Module.evalEquiv k X.V ((b₀) j))) (w y)
    rw [map_sum,map_zero] at h
    change ∑ i, (b₀).coord i ((b₀) j) • (f i).hom.hom y = 0 at h
    simpa [Module.Basis.coord_apply,Finsupp.single_apply,ite_smul] using h
  simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj

end CatLib.LeftCoideal
