/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:28:09 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.TwistedAction

/-! # Tensor comparison on weight spaces -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
variable {V U : FDRep ℂ G}
local notation "C" => FDRep ℂ G

variable [Finite G]
attribute [local instance] Fintype.ofFinite

theorem tensor_ext {M : Type} [AddCommGroup M] [Module ℂ M]
    {f g : V ⊗[ℂ] U →ₗ[ℂ] M}
    (h : ∀ (χ ψ : W) (v : V) (w : U), D.Weight χ v → D.Weight ψ w →
      f (v ⊗ₜ[ℂ] w) = g (v ⊗ₜ[ℂ] w)) : f = g := by
  apply TensorProduct.ext'
  intro v w
  rw [← D.sum_proj v, ← D.sum_proj w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun χ _ =>
    h χ ψ _ _ (D.proj_weight χ v) (D.proj_weight ψ w)

namespace System
variable {D} (S : D.System)
local notation "T" => S.Twist
local notation "F" => S.functor

def scale (V U : C) (j : (W) → (W) → ℂˣ) : Module.End ℂ (V ⊗[ℂ] U) :=
  ∑ χ : W, ∑ ψ : W, (j χ ψ : ℂ) • TensorProduct.map (D.proj V χ) (D.proj U ψ)

variable {χ ψ : D.A →* ℂˣ} {v : V} {w : U}

theorem scale_apply (j : (W) → (W) → ℂˣ) (h : D.Weight χ v) (e : D.Weight ψ w) :
    scale V U j (v ⊗ₜ[ℂ] w) = (j χ ψ : ℂ) • (v ⊗ₜ[ℂ] w) := by
  simp [scale, h.proj, e.proj, apply_ite (TensorProduct.tmul ℂ _)]
  rw [Finset.sum_eq_single χ]
  · simp
  · intro x _ n
    simp [n.symm]
  · simp

def tensor (V U : C) : Module.End ℂ (V ⊗[ℂ] U) := scale V U fun χ ψ => S.j χ ψ

theorem tensor_apply (h : D.Weight χ v) (e : D.Weight ψ w) :
    S.tensor V U (v ⊗ₜ[ℂ] w) = (S.j χ ψ : ℂ) • (v ⊗ₜ[ℂ] w) :=
  scale_apply _ h e

def tensorIso (V U : C) : (F).obj V ⊗ (F).obj U ≅ (F).obj (V ⊗ U) := by
  let i := fun χ ψ => (S.j χ ψ)⁻¹
  refine Action.mkIso ⟨InducedCategory.homMk (ModuleCat.ofHom (S.tensor V U)),
    InducedCategory.homMk (ModuleCat.ofHom (scale V U i)),?_,?_⟩ ?_
  · apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := V) (U := U)
    intro χ ψ v w h e
    change scale V U i (S.tensor V U (v ⊗ₜ[ℂ] w)) = v ⊗ₜ[ℂ] w
    rw [S.tensor_apply h e,map_smul, scale_apply i h e]
    simp only [i,Units.val_inv_eq_inv_val]
    exact smul_inv_smul₀ (S.j χ ψ).ne_zero (v ⊗ₜ[ℂ] w)
  · apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := V) (U := U)
    intro χ ψ v w h e
    change S.tensor V U (scale V U i (v ⊗ₜ[ℂ] w)) = v ⊗ₜ[ℂ] w
    rw [scale_apply i h e,map_smul,S.tensor_apply h e]
    simp only [i,Units.val_inv_eq_inv_val]
    exact inv_smul_smul₀ (S.j χ ψ).ne_zero (v ⊗ₜ[ℂ] w)
  · intro x
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := V) (U := U)
    intro χ ψ v w h e
    change S.tensor V U (S.operator V x v ⊗ₜ[ℂ] S.operator U x w) =
      S.operator (V ⊗ U) x (S.tensor V U (v ⊗ₜ[ℂ] w))
    rw [S.on_weight x h, S.on_weight x e, TensorProduct.smul_tmul_smul, map_smul,
      S.tensor_apply (h.translate _) (e.translate _),S.tensor_apply h e, map_smul,
      S.on_weight x (h.tensor e), smul_smul, smul_smul, ← Units.val_mul,← Units.val_mul,
      ← Units.val_mul, u_mul, ← mul_assoc,mul_div_cancel,mul_comm]
    rfl

omit [Finite G] in
theorem unit_weight (D : Datum G) (z : ℂ) : D.Weight 1 (V := 𝟙_ (FDRep ℂ G)) z := by
  intro a
  change z = (1 : ℂ) • z
  rw [one_smul]

def unitIso : 𝟙_ (FDRep ℂ (T)) ≅ (F).obj (𝟙_ C) := by
  refine Action.mkIso (Iso.refl _) fun x => ?_
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z = S.operator (𝟙_ C) x z
  rw [S.on_weight _ (unit_weight D z), u_one,Units.val_one,one_smul]
  rfl

end System
end Datum
end CatLib.Isocategorical
