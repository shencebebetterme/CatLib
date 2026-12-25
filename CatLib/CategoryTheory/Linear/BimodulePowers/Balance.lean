/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:24:08 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Left
public import CatLib.CategoryTheory.Linear.BimodulePowers.Right


/-! # Balancing in all slots and the commutation of opposite actions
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

theorem rightAt_act (X : Fin n → Modules k R) (i : Fin (n+1))
    (a : R) (p : power k R n) (t : raw X) :
    rightAt X i a (act X p t) = act X p (rightAt X i a t) := by
  induction n with
  | zero => exact mul_assoc (show R from p) (show R from t) a
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
    | pure b p =>
      induction t using raw_induction with
      | pure m s =>
        cases i using Fin.cases with
        | zero => rw [act_join, rightAt_first, rightAt_first, act_join, middle]
        | succ j => rw [act_join, rightAt_succ, rightAt_succ, act_join, ih]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The right action at each letter can be transferred to the left of its
successor (the final copy of R in the case of the last letter). -/
def Balanced (X : Fin n → Modules k R) (f : raw X →ₗ[k] V) : Prop :=
  ∀ (i : Fin n) (a : R) (t : raw X),
    f (rightAt X i.castSucc a t) = f (act X (slot k R i.succ a) t)

theorem π_balanced (X : Fin n → Modules k R) : Balanced X (π X) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i a t
    induction t using raw_induction with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | pure m s =>
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, rightAt_first, act_succ, π_prepend, π_prepend, π_first, balanced]
      | succ j =>
        rw [Fin.castSucc_succ, rightAt_succ, act_succ, π_prepend, π_prepend, ih _ j]

end CatLib.BimodulePowers
