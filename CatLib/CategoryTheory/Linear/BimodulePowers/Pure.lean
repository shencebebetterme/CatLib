/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:36:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Faces


/-! # Products of labels on pure tensors

In particular the coface inserts exactly one unit, at the specified
vertex. Every element is a sum of these pure tensors.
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

/-- The decomposable tensor determined by a list of labels. -/
def pureTensor (k : Type u) [CommRing k] {R : Type u} [Ring R] [Algebra k R] :
    {n : ℕ} → (Fin (n+1) → R) → power k R n
  | 0, x => x 0
  | _+1, x => join (x 0) (pureTensor k (fun j => x j.succ))

theorem pure_cons (a : R) (x : Fin (n+1) → R) :
    pureTensor k (Fin.cons a x) = join a (pureTensor k x) := rfl

theorem pure_induction {P : power k R n → Prop} (p : power k R n)
    (single : ∀ x, P (pureTensor k x)) (add : ∀ a b, P a → P b → P (a+b)) : P p := by
  induction n with
  | zero => exact single (fun _ => p)
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy => exact add x y hx hy
    | pure a p =>
      refine ih (P := fun t => P (join a t)) p (fun x => single (Fin.cons a x)) ?_
      intro x y hx hy
      have e : join a (x+y) = join a x + join a y := TensorProduct.tmul_add _ _ _
      rw [e]
      exact add _ _ hx hy

theorem insertAlg_pure (i : Fin (n+2)) (x : Fin (n+1) → R) :
    insertAlg k R i (pureTensor k x) = pureTensor k (i.insertNth 1 x) := by
  change insertUnit k R i (pureTensor k x) = _
  induction n with
  | zero =>
    cases i using Fin.cases with
    | zero => rw [insertUnit_zero, Fin.insertNth_zero', pure_cons]
    | succ i =>
      obtain rfl : i = 0 := Fin.ext (by omega)
      rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [insertUnit_zero, Fin.insertNth_zero', pure_cons]
    | succ i =>
      have e : x = Fin.cons (x 0) (fun j => x j.succ) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [e, Fin.insertNth_succ_cons, pure_cons, pure_cons, insertUnit_succ, ih]

theorem face_pure (i : Fin (n+2)) (z : centre k R n) (x : Fin (n+1) → R)
    (h : z.val = pureTensor k x) :
    ((algebra k R).δ i z : centre k R (n+1)).val = pureTensor k (i.insertNth 1 x) := by
  rw [face, h, insertAlg_pure]

end CatLib.BimodulePowers
