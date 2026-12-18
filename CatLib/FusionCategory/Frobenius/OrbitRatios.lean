/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:29:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MovingActor
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Three distinct Galois ratios on every orbit

For an integral matrix, a nonvanishing eigenvector and its first
two Galois translates are independent when the eigenvalue is moved
by the square of the automorphism. All three vectors factor through
the pointwise ratio of the first translate to the original vector,
up to multiplication by the original vector.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
open Module

theorem three_rat_conjugates {J : Type*} [Fintype J] [Nonempty J] (v : J → ℂ)
    (nv : ∀ i, v i ≠ 0) (M : J → J → ℚ) (z : ℂ)
    (row : ∀ i, ∑ j, (M i j : ℂ) * v j = z * v i)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ ^ 2) z ≠ z) :
    LinearIndependent ℂ (fun (k : Fin 3) i => (![1,σ,σ^2] : Fin 3 → ℂ ≃ₐ[ℚ] ℂ) k (v i)) := by
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![1,σ,σ^2]
  have m : σ z ≠ z := by
    intro h
    apply move
    rw [pow_two,AlgEquiv.mul_apply,h,h]
  have u : (σ^2) z ≠ σ z := by
    rw [pow_two,AlgEquiv.mul_apply]
    exact fun h => m (σ.injective h)
  have inj : Function.Injective (fun k => τ k z) := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (m eq.symm).elim
    · exact (move eq.symm).elim
    · exact (m eq).elim
    · exact (u eq.symm).elim
    · exact (move eq).elim
    exact (u eq).elim
  let A : Matrix J J ℂ := fun i j => M i j
  have li : LinearIndependent ℂ (fun k i => τ k (v i)) := by
    apply End.eigenvectors_linearIndependent' A.mulVecLin _ inj
    intro k
    refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
    · funext i
      change ∑ j, (M i j : ℂ) * τ k (v j) = τ k z * τ k (v i)
      simpa only [map_sum,map_mul,map_ratCast] using congrArg (τ k) (row i)
    intro eq
    let i := Classical.arbitrary J
    exact ((map_ne_zero (τ k)).mpr (nv i)) (congrFun eq i)
  exact li

theorem three_conjugates {J : Type*} [Fintype J] [Nonempty J] (v : J → ℂ)
    (nv : ∀ i, v i ≠ 0) (M : J → J → ℤ) (z : ℂ)
    (row : ∀ i, ∑ j, (M i j : ℂ) * v j = z * v i)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ ^ 2) z ≠ z) :
    LinearIndependent ℂ (fun (k : Fin 3) i => (![1,σ,σ^2] : Fin 3 → ℂ ≃ₐ[ℚ] ℂ) k (v i)) := by
  apply three_rat_conjugates v nv (fun i j => (M i j : ℚ)) z _ σ move
  simpa only [Rat.cast_intCast] using row

theorem three_ratios {J : Type*} [Fintype J] [Nonempty J] (v : J → ℂ)
    (nv : ∀ i, v i ≠ 0) (M : J → J → ℤ) (z : ℂ)
    (row : ∀ i, ∑ j, (M i j : ℂ) * v j = z * v i)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ ^ 2) z ≠ z) :
    3 ≤ (univ.image fun i => σ (v i) / v i).card := by
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![1,σ,σ^2]
  have li := three_conjugates v nv M z row σ move
  let r (i : J) := σ (v i) / v i
  let S := univ.image r
  let p (i : J) : S := ⟨r i,mem_image_of_mem _ (mem_univ i)⟩
  let L : (S → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun f i => f (p i) * v i
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [mul_assoc] }
  let y : Fin 3 → S → ℂ := ![fun _ => 1,fun t => t.val,fun t => σ t.val * t.val]
  have eq : L ∘ y = fun k i => τ k (v i) := by
    funext k i
    fin_cases k
    · exact one_mul _
    · exact div_mul_cancel₀ _ (nv i)
    change σ (σ (v i) / v i) * (σ (v i) / v i) * v i = (σ^2) (v i)
    rw [mul_assoc,div_mul_cancel₀ _ (nv i),map_div₀,div_mul_cancel₀ _ ((map_ne_zero σ).mpr (nv i)),
      pow_two,AlgEquiv.mul_apply]
  have h := (LinearIndependent.of_comp L (v := y) (eq.symm ▸ li)).fintype_card_le_finrank
  simpa [S,r] using h

end CatLib.Frobenius.Tower
