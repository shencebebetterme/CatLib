/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:22:46 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Raw
public import CatLib.CategoryTheory.Linear.BimodulePowers.Tensors


/-! # The left action of the vertex algebra on ordinary tensors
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

def leftAlg (M : Modules k R) : R →ₐ[k] Module.End k M.X :=
  AlgHom.ofLinearMap (left M) (LinearMap.ext (left_one M))
    (fun a b => LinearMap.ext (left_mul M a b))

/-- Act on each letter from the left and on the terminal copy of R. -/
def act : {n : ℕ} → (X : Fin n → Modules k R) → power k R n →ₐ[k] Module.End k (raw X)
  | 0, _ => Algebra.lmul k R
  | _+1, X => (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (M := (X 0).X) (N := raw (tail X))).comp
        (Algebra.TensorProduct.map (leftAlg (X 0)) (act (tail X)))

theorem act_empty (X : Fin 0 → Modules k R) (a b : R) : act X a b = a*b := rfl

theorem act_join (X : Fin (n+1) → Modules k R) (a : R) (p : power k R n)
    (m : (X 0).X) (t : raw (tail X)) :
    act X (join a p) (prepend X m t) =
      prepend X (left (X 0) a m) (act (tail X) p t) := rfl

theorem act_first (X : Fin (n+1) → Modules k R) (a : R)
    (m : (X 0).X) (t : raw (tail X)) :
    act X (slot k R 0 a) (prepend X m t) = prepend X (left (X 0) a m) t := by
  rw [slot_zero, act_join, map_one, Module.End.one_apply]

theorem act_succ (X : Fin (n+1) → Modules k R) (i : Fin (n+1)) (a : R)
    (m : (X 0).X) (t : raw (tail X)) :
    act X (slot k R i.succ a) (prepend X m t) =
      prepend X m (act (tail X) (slot k R i a) t) := by
  rw [slot_succ, act_join, left_one]

theorem act_natural {X Y : Fin n → Modules k R} (f : X ⟶ Y) (p : power k R n) (t : raw X) :
    rawMap f (act X p t) = act Y p (rawMap f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
    | pure a p =>
      induction t using raw_induction with
      | pure m s => rw [act_join, rawMap_prepend, rawMap_prepend, act_join, map_left, ih]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

attribute [local irreducible] left

set_option backward.isDefEq.respectTransparency true in
theorem π_first (X : Fin n → Modules k R) (a : R) (t : raw X) :
    π X (act X (slot k R 0 a) t) = left (word X) a (π X t) := by
  cases n with
  | zero => exact (unit_left (k := k) a (show R from t)).symm
  | succ n =>
    induction t using raw_induction with
    | pure m s =>
      rw [act_first, π_prepend, π_prepend]
      exact (left_pair (M := X 0) (N := word (tail X)) a m (π _ s)).symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end CatLib.BimodulePowers
