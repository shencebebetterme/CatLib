/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:16:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Primitive
public import Mathlib.Data.ZMod.Basic

/-! # Comodules from square-zero integral endomorphisms -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Primitive
open CategoryTheory MonoidalCategory Category Limits BraidedCategory
open ModuleCat.MonoidalCategory LaxCentralCoalgebra
open scoped ComonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {A : ModuleCat.{0} ℤ} (D : A →ₗ[ℤ] A)

def comodule (sq : ∀ m, D (D m) = 0) : Comodule K where
  A := A
  a := coact D
  counit := by
    change coact D ≫ eps ▷ A ≫ (λ_ A).hom = 𝟙 A
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (λ_ A).hom ((eps ▷ A) (g ⊗ₜ[ℤ] m + x ⊗ₜ[ℤ] D m)) = m
    rw [map_add]
    change (λ_ A).hom ((1 : ℤ) ⊗ₜ[ℤ] m + (0 : ℤ) ⊗ₜ[ℤ] D m) = m
    rw [TensorProduct.zero_tmul,add_zero]
    exact ConcreteCategory.congr_hom (λ_ A).inv_hom_id m
  coassoc := by
    change coact D ≫ coact differential ▷ A ≫ (α_ K K A).hom = coact D ≫ K ◁ coact D
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (α_ K K A).hom ((coact differential ▷ A) (g ⊗ₜ[ℤ] m + x ⊗ₜ[ℤ] D m)) =
      (K ◁ coact D) (g ⊗ₜ[ℤ] m + x ⊗ₜ[ℤ] D m)
    rw [map_add,map_add (ConcreteCategory.hom (K ◁ coact D))]
    change (α_ K K A).hom (coact differential g ⊗ₜ[ℤ] m + coact differential x ⊗ₜ[ℤ] D m) =
      g ⊗ₜ[ℤ] (g ⊗ₜ[ℤ] m + x ⊗ₜ[ℤ] D m) + x ⊗ₜ[ℤ] (g ⊗ₜ[ℤ] D m + x ⊗ₜ[ℤ] D (D m))
    rw [dg,dx,sq,TensorProduct.tmul_zero,add_zero,TensorProduct.add_tmul,
      TensorProduct.tmul_add,map_add,map_add,add_assoc]
    rfl

def trivial (A : ModuleCat.{0} ℤ) : Comodule K := comodule (0 : A →ₗ[ℤ] A) (fun _ => rfl)

def twice : K →ₗ[ℤ] K := 2 • differential

theorem twice_apply (v : K) : twice v = (2 * v.2,0) := by
  change (2 : ℕ) • ((v.2,0) : ℤ × ℤ) = _
  simp [two_smul,two_mul]

def M : Comodule K := comodule twice (fun v => by rw [twice_apply,twice_apply]; exact Prod.ext (mul_zero _) rfl)
abbrev N : Comodule K := trivial (ModuleCat.of ℤ ℤ)
abbrev P : Comodule K := trivial (ModuleCat.of ℤ (ZMod 2))

end CatLib.Bimonad.Primitive
