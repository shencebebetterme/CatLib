/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:31:31 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Coordinates


/-! # Reading an interval with a new free factor on its left
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

variable (M : Modules k R)

/-- A left label of a new outer bimodule followed by any element. -/
def first (a : R) (x : M.X) : ((free k R) ⊗ M).X :=
  pair (free k R) M (a ⊗ₜ[k] (1 : R)) x

theorem first_left (a b : R) (x : M.X) :
    left ((free k R) ⊗ M) a (first M b x) = first M (a*b) x := by
  rw [first, left_pair, free_left]
  rfl

@[elab_as_elim] theorem front_induction {P : ((free k R) ⊗ M).X → Prop}
    (x : ((free k R) ⊗ M).X)
    (pure : ∀ a y, P (first M a y)) (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  obtain ⟨t,rfl⟩ := (front M).surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a y => exact pure a y
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

variable (r : R →ₐ[k] S) (g : M.X →ₗ[k] S)

/-- Extend a coordinate to the new initial interval. -/
def initial : ((free k R) ⊗ M).X →ₗ[k] S :=
  (productMap r.toLinearMap g).comp (front M).symm.toLinearMap

theorem initial_first (a : R) (x : M.X) : initial M r g (first M a x) = r a * g x := by
  change productMap r.toLinearMap g ((front M).symm (front M (a ⊗ₜ[k] x))) = _
  rw [LinearEquiv.symm_apply_apply, productMap_tmul]
  rfl

theorem initial_left (a : R) (x : ((free k R) ⊗ M).X) :
    initial M r g (left ((free k R) ⊗ M) a x) = r a * initial M r g x := by
  induction x using front_induction with
  | pure b y => rw [first_left, initial_first, initial_first, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, hx, hy]

variable {M} {N P : Modules k R}

/-- The new initial letter stays fixed while the old intervals compose. -/
theorem first_mul (f : M ⊗ N ⟶ P) (a : R) (x : M.X) (y : N.X) :
    underlying ((α_ (free k R) M N).hom ≫ free k R ◁ f)
      (pair (free k R ⊗ M) N (first M a x) y) =
      first P a (underlying f (pair M N x y)) := by
  rw [underlying_comp, first, reassociate, ← id_tensorHom, map_pair, underlying_id]
  rfl

theorem initial_mul (f : M ⊗ N ⟶ P) (h : N.X →ₗ[k] S) (l : P.X →ₗ[k] S)
    (e : ∀ x y, l (underlying f (pair M N x y)) = g x * h y)
    (x : ((free k R) ⊗ M).X) (y : N.X) :
    initial P r l (underlying ((α_ (free k R) M N).hom ≫ free k R ◁ f)
      (pair (free k R ⊗ M) N x y)) = initial M r g x * h y := by
  induction x using front_induction with
  | pure a u => rw [first_mul, initial_first, initial_first, e, mul_assoc]
  | add x y' hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, hx, hy, add_mul]

end CatLib.BimodulePowers
