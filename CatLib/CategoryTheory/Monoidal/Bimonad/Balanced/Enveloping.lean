/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:04:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Induction
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The enveloping algebra and the universal property of bimodule tensor products -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Balanced
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory ModuleEilenbergWatts
open scoped ModuleCat
universe u v
open scoped TensorProduct
open MulOpposite
variable {k R B : Type u} [CommRing k] [Ring R] [Ring B] [Algebra k R] [Algebra k B]

structure Frame (k R B : Type u) [CommRing k] [Ring R] [Ring B] [Algebra k R] [Algebra k B] where
  e : R ⊗[k] Rᵐᵒᵖ ≃ₐ[k] B

namespace Frame
variable (c : Frame k R B)

def standard (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Frame k R (R ⊗[k] Rᵐᵒᵖ) := ⟨AlgEquiv.refl⟩

def l : R →ₐ[k] B := c.e.toAlgHom.comp Algebra.TensorProduct.includeLeft
def t : Rᵐᵒᵖ →ₐ[k] B := c.e.toAlgHom.comp Algebra.TensorProduct.includeRight
def r (b : R) := c.t (op b)

theorem prod (a b : R) : c.l a * c.r b = c.e (a ⊗ₜ[k] op b) := by
  change c.e (a ⊗ₜ[k] 1) * c.e (1 ⊗ₜ[k] op b) = _
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem commute (a b : R) : c.l a * c.r b = c.r b * c.l a := by
  rw [prod]
  change _ = c.e (1 ⊗ₜ[k] op b) * c.e (a ⊗ₜ[k] 1)
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem r_mul (a b : R) : c.r (a*b) = c.r b * c.r a := map_mul c.t (op b) (op a)
theorem r_one : c.r 1 = 1 := map_one c.t

def flip : Frame k Rᵐᵒᵖ B :=
  ⟨((Algebra.TensorProduct.congr (AlgEquiv.refl : Rᵐᵒᵖ ≃ₐ[k] Rᵐᵒᵖ)
      (AlgEquiv.opOp k R).symm).trans (Algebra.TensorProduct.comm k _ _)).trans c.e⟩

theorem flip_l (a : Rᵐᵒᵖ) : c.flip.l a = c.r a.unop := rfl
theorem flip_r (a : Rᵐᵒᵖ) : c.flip.r a = c.l a.unop := rfl

theorem induction {P : B → Prop} (add : ∀ a b, P a → P b → P (a+b))
    (pure : ∀ a b, P (c.l a * c.r b)) (x : B) : P x := by
  obtain ⟨x,rfl⟩ := c.e.surjective x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul a b => have h := pure a b.unop; rw [prod] at h; exact h

variable {M N P : ModuleCat.{u} B}

/-- The ordinary balanced product, specified by its universal property
for maps to bimodules with the outer actions. -/
structure Product (M N P : ModuleCat.{u} B) where
  pair : M →+ N →+ P
  left (a : R) (x : M) (y : N) : pair (c.l a • x) y = c.l a • pair x y
  right (a : R) (x : M) (y : N) : pair x (c.r a • y) = c.r a • pair x y
  balance (a : R) (x : M) (y : N) : pair (c.r a • x) y = pair x (c.l a • y)
  desc (X : ModuleCat.{u} B) (g : M →+ N →+ X)
      (hl : ∀ a x y, g (c.l a • x) y = c.l a • g x y)
      (hr : ∀ a x y, g x (c.r a • y) = c.r a • g x y)
      (hb : ∀ a x y, g (c.r a • x) y = g x (c.l a • y)) :
    ∃! f : P ⟶ X, ∀ x y, f.hom (pair x y) = g x y

variable {c}

def Product.flip (q : c.Product M N P) : c.flip.Product N M P where
  pair := q.pair.flip
  left a x y := q.right a.unop y x
  right a x y := q.left a.unop y x
  balance a x y := (q.balance a.unop y x).symm
  desc X g hl hr hb := by
    obtain ⟨f,h,w⟩ := q.desc X g.flip (fun a x y => hr (op a) y x)
      (fun a x y => hl (op a) y x) (fun a x y => (hb (op a) y x).symm)
    exact ⟨f,fun x y => h y x,fun f b => w f fun x y => b y x⟩

end Frame
end CatLib.Bimonad.Balanced
