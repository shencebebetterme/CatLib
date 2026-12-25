/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:25:21 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Descent
public import CatLib.CategoryTheory.Linear.BimodulePowers.Balance


/-! # The universal property of a balanced word

Curry the first argument and descend the remaining ones simultaneously,
using a module of linear maps as target. The only relation remaining
is then exactly the binary balancing relation.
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

variable {V : Type u} [AddCommGroup V] [Module k V]

/-- Remove the first argument of an ordinary linear map. -/
def partialMap (X : Fin (n+1) → Modules k R) (f : raw X →ₗ[k] V) :
    raw (tail X) →ₗ[k] (X 0).X →ₗ[k] V :=
  (TensorProduct.curry f).flip

theorem partialMap_apply (X : Fin (n+1) → Modules k R) (f : raw X →ₗ[k] V)
    (t : raw (tail X)) (m : (X 0).X) :
    partialMap X f t m = f (prepend X m t) := rfl

theorem Balanced.of_tail {X : Fin (n+1) → Modules k R} {f : raw X →ₗ[k] V}
    (h : Balanced X f) : Balanced (tail X) (partialMap X f) := by
  intro i a s
  refine LinearMap.ext fun m => ?_
  have e := h i.succ a (prepend X m s)
  rw [Fin.castSucc_succ, rightAt_succ, act_succ] at e
  exact e

theorem Balanced.factors {X : Fin n → Modules k R} {f : raw X →ₗ[k] V}
    (h : Balanced X f) : ∃ g : (word X).X →ₗ[k] V, ∀ t, g (π X t) = f t := by
  induction n generalizing V with
  | zero => exact ⟨f, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih h.of_tail
    have e (m : (X 0).X) (t : raw (tail X)) :
        g.flip m (π (tail X) t) = f (prepend X m t) := LinearMap.congr_fun (hg t) m
    have b (a : R) (m : (X 0).X) (w : (word (tail X)).X) :
        g.flip (right (X 0) a m) w = g.flip m (left (word (tail X)) a w) := by
      obtain ⟨t,rfl⟩ := π_surjective _ w
      rw [← π_first, e, e]
      have w := h 0 a (prepend X m t)
      rw [Fin.castSucc_zero, rightAt_first, act_succ] at w
      exact w
    refine ⟨desc (X 0) (word (tail X)) g.flip b, fun t => ?_⟩
    induction t using raw_induction with
    | pure m s =>
      exact (desc_pair (X 0) (word (tail X)) g.flip b m (π _ s)).trans (e m s)
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable {X : Fin n → Modules k R} {f : raw X →ₗ[k] V}

def Balanced.lift (h : Balanced X f) : (word X).X →ₗ[k] V := h.factors.choose

theorem Balanced.lift_π (h : Balanced X f) (t : raw X) : h.lift (π X t) = f t :=
  h.factors.choose_spec t

/-- Balanced maps are precisely the linear maps from the quotient. -/
theorem balanced_iff :
    Balanced X f ↔ ∃! g : (word X).X →ₗ[k] V, ∀ t, g (π X t) = f t := by
  constructor
  · intro h
    refine ⟨h.lift, h.lift_π, fun g hg => LinearMap.ext fun x => ?_⟩
    obtain ⟨t,rfl⟩ := π_surjective X x
    exact (hg t).trans (h.lift_π t).symm
  · rintro ⟨g,hg,-⟩ i a t
    rw [← hg, ← hg, π_balanced _ i]

end CatLib.BimodulePowers
