/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:27:43 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Free
public import CatLib.CategoryTheory.Linear.BimodulePowers.Central


/-! # Specialization at a tuple of free bimodules

The underlying k-module of its balanced word identifies with the whole
tensor algebra in that degree. The generator goes to its unit.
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

variable (k R)

def sample (n : ℕ) : Fin n → Modules k R := fun _ => free k R

/-- A tensor of n distinguished generators followed by 1. -/
def origin : (n : ℕ) → raw (sample k R n)
  | 0 => (1 : R)
  | n+1 => prepend (sample k R (n+1)) (generator k R) (origin n)

/-- Cancel one free factor at each balancing relation. -/
def carrier : (n : ℕ) → power k R n ≃ₗ[k] (word (sample k R n)).X
  | 0 => LinearEquiv.refl k R
  | n+1 => (TensorProduct.congr (LinearEquiv.refl k R) (carrier n)).trans
      (front (word (sample k R n)))

variable {k R}

theorem carrier_join (a : R) (p : power k R n) :
    carrier k R (n+1) (join a p) =
      pair (free k R) (word (sample k R n)) (a ⊗ₜ[k] (1 : R)) (carrier k R n p) := rfl

theorem carrier_act (p : power k R n) :
    carrier k R n p = π (sample k R n) (act (sample k R n) p (origin k R n)) := by
  induction n with
  | zero => exact (mul_one (show R from p)).symm
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy]
    | pure a p =>
      rw [carrier_join, ih, origin, act_join, π_prepend]
      have e : left (sample k R (n+1) 0) a (generator k R) = a ⊗ₜ[k] (1 : R) := by
        change left (free k R) a ((1 : R) ⊗ₜ[k] (1 : R)) = _
        rw [free_left, mul_one]
      rw [e]
      rfl

variable (k R n)

theorem carrier_one : carrier k R n 1 = π (sample k R n) (origin k R n) := by
  rw [carrier_act, map_one, Module.End.one_apply]

variable {k R n}

/-- Evaluate on the free generators, without assuming centrality. -/
def value (t : Operators k R n) : power k R n :=
  (carrier k R n).symm (underlying (t.asHom.app (sample k R n)) (carrier k R n 1))

theorem value_spec (t : Operators k R n) :
    underlying (t.asHom.app (sample k R n)) (π _ (origin k R n)) =
      π _ (act (sample k R n) (value t) (origin k R n)) := by
  rw [← carrier_act, ← carrier_one, value, LinearEquiv.apply_symm_apply]

theorem value_onWords (z : centre k R n) :
    value (onWords k R n z) = z.val := by
  apply (carrier k R n).injective
  rw [carrier_act, ← value_spec, onWords_apply, ← carrier_act]

end CatLib.BimodulePowers
