/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:35:36 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Cosimplicial


/-! # Cofaces insert the unit in an arbitrary tensor factor

First compute the map on the full tensor algebra, where it is already
multiplicative. Then restrict to its centre.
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

open SimplexCategory Simplicial
variable {m : ℕ}

theorem push_id (p : power k R n) : push k R id p = p := contract_id p

theorem push_succ (f : Fin (n+1) → Fin (m+1)) (p : power k R n) :
    push k R (fun i => (f i).succ) p = rest (push k R f p) :=
  contract_comp (fun i => slot k R (f i)) rest p

theorem push_head (f : Fin (n+2) → Fin (m+2)) (g : Fin (n+1) → Fin (m+1))
    (h : f 0 = 0) (e : ∀ i, f i.succ = (g i).succ) (a : R) (p : power k R n) :
    push k R f (join a p) = join a (push k R g p) := by
  rw [push_join, h, funext e, push_succ, split_join]

variable (k R)

def insertUnit (i : Fin (n+2)) : power k R n →ₗ[k] power k R (n+1) :=
  push k R i.succAbove

variable {k R}

theorem insertUnit_zero (p : power k R n) : insertUnit k R 0 p = join 1 p := by
  rw [insertUnit, Fin.succAbove_zero]
  exact (push_succ id p).trans (congrArg rest (push_id p))

theorem insertUnit_succ (i : Fin (n+2)) (a : R) (p : power k R n) :
    insertUnit k R i.succ (join a p) = join a (insertUnit k R i p) :=
  push_head _ _ (Fin.succ_succAbove_zero i) (Fin.succ_succAbove_succ i) a p

theorem insertUnit_one (a : R) :
    insertUnit k R (1 : Fin 2) a = join a (1 : power k R 0) := rfl

theorem insertUnit_mul (i : Fin (n+2)) (p q : power k R n) :
    insertUnit k R i (p*q) = insertUnit k R i p * insertUnit k R i q := by
  induction n with
  | zero =>
    cases i using Fin.cases with
    | zero => rw [insertUnit_zero, insertUnit_zero, insertUnit_zero, join_mul, one_mul]
    | succ i =>
      obtain rfl : i = 0 := Fin.ext (by omega)
      change insertUnit k R (1 : Fin 2) ((show R from p) * (show R from q)) =
        insertUnit k R (1 : Fin 2) (show R from p) * insertUnit k R (1 : Fin 2) (show R from q)
      rw [insertUnit_one, insertUnit_one, insertUnit_one, join_mul, one_mul]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [insertUnit_zero, insertUnit_zero, insertUnit_zero, join_mul, one_mul]
    | succ i =>
      induction p using tensor_induction with
      | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
      | pure a p =>
        induction q using tensor_induction with
        | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
        | pure b q =>
          rw [join_mul, insertUnit_succ, insertUnit_succ, insertUnit_succ, join_mul, ih]

variable (k R)

/-- The coface of the ambient associative tensor algebra. -/
def insertAlg (i : Fin (n+2)) : power k R n →ₐ[k] power k R (n+1) :=
  AlgHom.ofLinearMap (insertUnit k R i)
    (contract_one (fun j => slot k R (i.succAbove j))) (insertUnit_mul i)

variable {k R}

theorem insertAlg_slot (i : Fin (n+2)) (j : Fin (n+1)) (a : R) :
    insertAlg k R i (slot k R j a) = slot k R (i.succAbove j) a :=
  push_slot i.succAbove j a

/-- The cofaces in Proposition 6 are induced by the algebra maps. -/
theorem face (i : Fin (n+2)) (z : centre k R n) :
    ((algebra k R).δ i z : centre k R (n+1)).val = insertAlg k R i z.val :=
  centreMap_val (δ i).toOrderHom z

end CatLib.BimodulePowers
