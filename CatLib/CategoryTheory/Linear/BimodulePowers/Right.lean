/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:23:22 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Raw


/-! # Right actions at letters and the final vertex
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

/-- Independent right multiplications, including the terminal one. -/
def rightAt : {n : ℕ} → (X : Fin n → Modules k R) → Fin (n+1) → R → Module.End k (raw X)
  | 0, _, _, a => LinearMap.mulRight k a
  | _+1, X, i, a => Fin.cases ((right (X 0) a).rTensor (raw (tail X)))
    (fun j => (rightAt (tail X) j a).lTensor (X 0).X) i

theorem rightAt_empty (X : Fin 0 → Modules k R) (a b : R) :
    rightAt X 0 a b = b*a := rfl

theorem rightAt_first (X : Fin (n+1) → Modules k R) (a : R)
    (m : (X 0).X) (t : raw (tail X)) :
    rightAt X 0 a (prepend X m t) = prepend X (right (X 0) a m) t := rfl

theorem rightAt_succ (X : Fin (n+1) → Modules k R) (i : Fin (n+1)) (a : R)
    (m : (X 0).X) (t : raw (tail X)) :
    rightAt X i.succ a (prepend X m t) = prepend X m (rightAt (tail X) i a t) := rfl

attribute [local irreducible] right

set_option backward.isDefEq.respectTransparency true in
theorem π_last (X : Fin n → Modules k R) (a : R) (t : raw X) :
    π X (rightAt X (Fin.last n) a t) = right (word X) a (π X t) := by
  induction n with
  | zero => exact (unit_right (k := k) a (show R from t)).symm
  | succ n ih =>
    induction t using raw_induction with
    | pure m s =>
      rw [← Fin.succ_last, rightAt_succ, π_prepend, π_prepend, ih]
      exact (right_pair (M := X 0) (N := word (tail X)) a m (π _ s)).symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end CatLib.BimodulePowers
