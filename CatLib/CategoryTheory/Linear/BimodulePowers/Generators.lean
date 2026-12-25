/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:28:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Specialization


/-! # The free generators test all tuple endomorphisms

An ordinary tensor is a sum of images of the universal tensor, allowing
also multiplication at its right endpoint. This avoids any finiteness
hypotheses on the algebra and on its bimodules.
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

/-- Prepend a map sending the first generator to a chosen vector. -/
def extend (X : Fin (n+1) → Modules k R) (m : (X 0).X)
    (f : sample k R n ⟶ tail X) : sample k R (n+1) ⟶ X :=
  fun i => Fin.cases (motive := fun j => free k R ⟶ X j)
    (onGenerator (X 0) m) (fun j => f j) i

theorem extend_origin (X : Fin (n+1) → Modules k R) (m : (X 0).X)
    (f : sample k R n ⟶ tail X) :
    rawMap (extend X m f) (origin k R (n+1)) = prepend X m (rawMap f (origin k R n)) := by
  rw [origin, rawMap_prepend]
  change prepend X (underlying (onGenerator (X 0) m) (generator k R)) (rawMap f _) = _
  rw [onGenerator_apply]

theorem prepend_add (X : Fin (n+1) → Modules k R) (m : (X 0).X)
    (s t : raw (tail X)) :
    prepend X m (s+t) = prepend X m s + prepend X m t := TensorProduct.tmul_add _ _ _

theorem generated (X : Fin n → Modules k R) {P : raw X → Prop} (t : raw X)
    (base : ∀ (f : sample k R n ⟶ X) (a : R),
      P (rightAt X (Fin.last n) a (rawMap f (origin k R n))))
    (add : ∀ x y, P x → P y → P (x+y)) : P t := by
  induction n with
  | zero =>
    let f : sample k R 0 ⟶ X := fun i => Fin.elim0 i
    have h := base f t
    change P ((1 : R) * (show R from t)) at h
    rw [one_mul] at h
    exact h
  | succ n ih =>
    induction t using raw_induction with
    | add x y hx hy => exact add x y hx hy
    | pure m s =>
      refine ih (tail X) (P := fun s => P (prepend X m s)) s ?_ ?_
      · intro f a
        have e := base (extend X m f) a
        rw [extend_origin, ← Fin.succ_last, rightAt_succ] at e
        exact e
      · intro x y hx hy
        rw [prepend_add]
        exact add _ _ hx hy

/-- Naturality determines the value on every tuple and every input. -/
theorem recover (t : Operators k R n) (X : Fin n → Modules k R) (s : raw X) :
    underlying (t.asHom.app X) (π X s) = π X (act X (value t) s) := by
  refine generated X (P := fun x => underlying (t.asHom.app X) (π X x) =
    π X (act X (value t) x)) s ?_ ?_
  · intro f a
    rw [π_last, map_right, ← rightAt_act, π_last, ← π_natural, ← act_natural,
      ← π_natural, ← value_spec, ← underlying_comp, ← underlying_comp]
    apply congrArg (right (word X) a)
    exact congrArg (fun g => underlying g (π _ (origin k R n))) (t.asHom.naturality f)
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]

end CatLib.BimodulePowers
