/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:36:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Pure


/-! # Codegeneracies multiply consecutive labels in their given order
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
variable (k R)

/-- The linear map identifying two adjacent vertices. -/
def combine (i : Fin (n+1)) : power k R (n+1) →ₗ[k] power k R n :=
  push k R i.predAbove

variable {k R}

theorem combine_zero (a : R) (p : power k R n) :
    combine k R 0 (join a p) = slot k R 0 a * p := by
  rw [combine, push_join, Fin.predAbove_right_zero,
    show (fun i : Fin (n+1) => Fin.predAbove 0 i.succ) = id by
      funext i; exact Fin.predAbove_zero_succ, push_id]

theorem combine_succ (i : Fin (n+1)) (a : R) (p : power k R (n+1)) :
    combine k R i.succ (join a p) = join a (combine k R i p) :=
  push_head _ _ Fin.predAbove_right_zero (Fin.succ_predAbove_succ i) a p

theorem combine_two (a b : R) :
    combine k R (0 : Fin 1) (join a (show power k R 0 from b)) = a*b :=
  combine_zero a _

theorem combine_first (a b : R) (p : power k R n) :
    combine k R 0 (join a (join b p)) = join (a*b) p := by
  rw [combine_zero, slot_zero, join_mul, one_mul]

/-- Merge labels i and i+1. -/
def merge : {n : ℕ} → Fin (n+1) → (Fin (n+2) → R) → Fin (n+1) → R
  | 0, _, x => fun _ => x 0 * x 1
  | _+1, i, x => Fin.cases
      (Fin.cons (x 0 * x 1) (fun j => x j.succ.succ))
      (fun l => Fin.cons (x 0) (merge l (fun j => x j.succ))) i

theorem merge_at (i : Fin (n+1)) (x : Fin (n+2) → R) :
    merge i x i = x i.castSucc * x i.succ := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (fun j => x j.succ)

theorem combine_pure (i : Fin (n+1)) (x : Fin (n+2) → R) :
    combine k R i (pureTensor k x) = pureTensor k (merge i x) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact combine_two (x 0) (x 1)
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact combine_first (x 0) (x 1) (pureTensor k (fun j => x j.succ.succ))
    | succ i =>
      change combine k R i.succ (join (x 0) (pureTensor k (fun j => x j.succ))) =
        join (x 0) (pureTensor k (merge i (fun j => x j.succ)))
      rw [combine_succ, ih]

theorem degeneracy (i : Fin (n+1)) (z : centre k R (n+1)) :
    ((algebra k R).σ i z : centre k R n).val = combine k R i z.val :=
  centreMap_val (σ i).toOrderHom z

theorem degeneracy_pure (i : Fin (n+1)) (z : centre k R (n+1)) (x : Fin (n+2) → R)
    (h : z.val = pureTensor k x) :
    ((algebra k R).σ i z : centre k R n).val = pureTensor k (merge i x) := by
  rw [degeneracy, h, combine_pure]

end CatLib.BimodulePowers
