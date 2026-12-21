/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:19:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Pure
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Cotensoring after reduction modulo two -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Primitive
open CategoryTheory MonoidalCategory Category Limits BraidedCategory
open ModuleCat.MonoidalCategory LaxCentralCoalgebra
open scoped ComonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A B : Comodule K}

def insert (V : ModuleCat.{0} ℤ) : V ⟶ K ⊗ V := ModuleCat.ofHom (TensorProduct.mk ℤ K V g)

theorem insert_action (t : Trivial A) (B : Comodule K) :
    A.a ▷ B.A ≫ (α_ K A.A B.A).hom = insert (A.A ⊗ B.A) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change (α_ K A.A B.A).hom (A.a m ⊗ₜ[ℤ] n) = _
  rw [t]
  rfl

theorem trivial_product (p : structureMap.Product A B) (t : Trivial A) (w : Trivial B) :
    Trivial p.obj := by
  have i : IsIso p.incl := inferInstanceAs (IsIso (p.isoOfEq (pair_trivial t w)).hom)
  have z : p.obj.a = insert p.obj.A := by
    change (show p.obj.A ⟶ K ⊗ p.obj.A from p.obj.a) = _
    rw [← cancel_mono (K ◁ p.incl),p.coaction,insert_action t]
    rfl
  intro m
  rw [z]
  rfl

theorem pair_mod_two (t : Trivial B) (kill : ∀ n : B.A, n + n = 0) :
    structureMap.first M B = second M B := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  apply (test_M t m n).mpr
  have h : twice m = differential m + differential m := two_smul ℕ (differential m)
  rw [h,TensorProduct.add_tmul,← TensorProduct.tmul_add,← TensorProduct.tmul_add,kill,
    TensorProduct.tmul_zero,TensorProduct.tmul_zero]

def npIso (p : structureMap.Product N P) : p.obj.A ≅ P.A :=
  p.isoOfEq (pair_trivial (isTrivial _) (isTrivial _)) ≪≫ λ_ P.A

theorem kill_np (p : structureMap.Product N P) (n : p.obj.A) : n + n = 0 := by
  apply (npIso p).toLinearEquiv.injective
  rw [map_add,map_zero]
  exact (show ∀ t : ZMod 2, t + t = 0 by decide) _

def rightIso (p : structureMap.Product N P) (q : structureMap.Product M p.obj) :
    q.obj.A ≅ K ⊗ P.A :=
  q.isoOfEq (pair_mod_two (trivial_product p (isTrivial _) (isTrivial _)) (kill_np p)) ≪≫
    whiskerLeftIso K (npIso p)

def splitModTwo : (K ⊗ P.A : ModuleCat ℤ) ≃ₗ[ℤ] (ZMod 2 × ZMod 2) :=
  TensorProduct.prodLeft ℤ ℤ ℤ ℤ (ZMod 2) ≪≫ₗ
    (TensorProduct.lid ℤ (ZMod 2)).prodCongr (TensorProduct.lid ℤ (ZMod 2))

end CatLib.Bimonad.Primitive
