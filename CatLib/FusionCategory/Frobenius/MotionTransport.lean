/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:15:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComplementTwists
public import CatLib.FusionCategory.Frobenius.WordMotion
public import CatLib.FusionCategory.Frobenius.DiskConjugation
import Mathlib.Tactic.Group

/-! # Transporting both tensors and twists between different lists of words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}



open Sphere
variable [Fintype I] {w : Fin n → I}
variable (r : ℕ)
local notation "π" => projection r (stabilizer w)

theorem Order.between {u v : Fin m → I} (o : Order w u) (o' : Order w v)
    (p : GroupOn m) (hp : v ∘ endpointPerm m p = u) :
    ∃ g : stabilizer w,
      coloredMove F w g ≫ (o'.iso F).hom = (o.iso F).hom ≫ block F u v p ∧
      ∀ x : stabilizer u, ∀ y : stabilizer v,
        sphereMap m (p * x.val) = sphereMap m (y.val * p) →
        π g * π (o.pull x) = π (o'.pull y) * π g := by
  cases o with
  | braid u a ha =>
    cases o' with
    | braid v b hb =>
      have hg : w ∘ endpointPerm _ (b⁻¹ * p * a) = w := by
        rw [map_mul,map_mul]
        change ((w ∘ endpointPerm _ b⁻¹) ∘ endpointPerm _ p) ∘ endpointPerm _ a = w
        rw [matching_inverse hb,hp,ha]
      refine ⟨⟨_,hg⟩,?_,?_⟩
      · rw [coloredMove_eq_block]
        change block F w w (b⁻¹ * p * a) ≫ block F w v b = block F w u a ≫ block F u v p
        rw [← block_mul _ _ _ _ _ _ hg,← block_mul _ _ _ _ _ _ ha,← mul_assoc,mul_inv_cancel_left]
      · intro x y eq
        rw [← map_mul,← map_mul]
        apply colored_congr
        change sphereMap n (b⁻¹ * p * a * (a⁻¹ * x.val * a⁻¹⁻¹)) =
          sphereMap n (b⁻¹ * y.val * b⁻¹⁻¹ * (b⁻¹ * p * a))
        rw [inv_inv,inv_inv]
        calc
          _ = sphereMap n (b⁻¹ * (p * x.val) * a) := by congr 1; group
          _ = sphereMap n (b⁻¹ * (y.val * p) * a) := by rw [map_mul,map_mul,eq,← map_mul,← map_mul]
          _ = _ := by congr 1; group

variable [Fintype K] {l : ℕ} {u : Fin m → K} {v : Fin l → K}
local notation "Q" => modelColors F E τ

theorem Motion.transport {γ : Family} {f : word Q u ⟶ word Q v}
    (h : Motion Q u v γ f) (o : Order w (τ ∘ u)) (o' : Order w (τ ∘ v)) :
    ∃ g : stabilizer w,
      (∀ x : 𝟙_ D ⟶ word F w,
        modelSpace F E τ v ((x ≫ coloredMove F w g) ≫ (o'.iso F).hom) =
          modelSpace F E τ u (x ≫ (o.iso F).hom) ≫ f) ∧
      ∀ x : stabilizer u, ∀ y : stabilizer v, ∀ δ : Family,
        y.val = δ l → sphereMap m (γ m * x.val) = sphereMap m (δ m * γ m) →
        π g * π (o.pull (relabelBraid τ _ x)) =
          π (o'.pull (relabelBraid τ _ y)) * π g := by
  cases h with
  | mk hu =>
    obtain ⟨g,hg,eq⟩ := o.between F r o' (γ m) (by rw [Function.comp_assoc,hu])
    refine ⟨g,?_,?_⟩
    · intro x
      rw [Category.assoc,hg,← Category.assoc]
      exact model_action F E τ _ hu _
    · intro x y δ hy he
      apply eq
      rw [← hy] at he
      exact he

end CatLib.Frobenius.Disk
