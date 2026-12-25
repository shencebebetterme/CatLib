/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:20:50 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Actions


/-! # Tensor algebras for the bimodule complex

There is one tensor factor for each vertex, including both endpoints.
The inclusions of the individual factors detect centrality.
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
local notation "𝓜" => Modules k R
local notation "𝒱" => ground k
local notation "A" => object k R

variable (k R)

/-- The algebra R raised to the tensor power n+1 over k. -/
def power : ℕ → AlgCat.{u} k
  | 0 => AlgCat.of k R
  | n+1 => AlgCat.of k (R ⊗[k] (power n))

/-- Include a single tensor factor. -/
def slot : {n : ℕ} → Fin (n+1) → R →ₐ[k] power k R n
  | 0, _ => AlgHom.id k R
  | _+1, i => Fin.cases Algebra.TensorProduct.includeLeft
    (fun j => Algebra.TensorProduct.includeRight.comp (slot j)) i

/-- Coefficient algebra for the identity on bimodules. -/
abbrev centre (n : ℕ) := Subalgebra.center k (power k R n)

variable {k R} {n : ℕ}

def join (a : R) (t : power k R n) : power k R (n+1) := a ⊗ₜ[k] t

theorem join_mul (a b : R) (s t : power k R n) :
    join a s * join b t = join (a*b) (s*t) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

@[simp] theorem join_one : join (1 : R) (1 : power k R n) = 1 := rfl

theorem slot_zero (a : R) :
    slot k R (n := n+1) 0 a = join a (1 : power k R n) := rfl

theorem slot_succ (i : Fin (n+1)) (a : R) :
    slot k R i.succ a = join 1 (slot k R i a) := rfl

@[elab_as_elim] theorem tensor_induction {P : power k R (n+1) → Prop}
    (t : power k R (n+1)) (pure : ∀ a p, P (join a p))
    (add : ∀ x y, P x → P y → P (x+y)) : P t := by
  change R ⊗[k] power k R n at t
  induction t using TensorProduct.inductionOn with
  | tmul a p => exact pure a p
  | add x y hx hy => exact add x y hx hy

def rest : power k R n →ₐ[k] power k R (n+1) := Algebra.TensorProduct.includeRight

theorem rest_apply (t : power k R n) : rest t = join 1 t := rfl

theorem split_join (a : R) (t : power k R n) :
    slot k R 0 a * rest t = join a t := by
  rw [slot_zero, rest_apply, join_mul, one_mul, mul_one]

theorem generate {P : power k R n → Prop} (t : power k R n)
    (single : ∀ (i : Fin (n+1)) (a : R), P (slot k R i a))
    (mul : ∀ x y, P x → P y → P (x*y))
    (add : ∀ x y, P x → P y → P (x+y)) : P t := by
  induction n with
  | zero => exact single 0 t
  | succ n ih =>
    induction t using tensor_induction with
    | add x y hx hy => exact add x y hx hy
    | pure a t =>
      rw [← split_join]
      apply mul _ _ (single 0 a)
      exact ih (P := fun x => P (rest x)) t (fun i r => single i.succ r)
        (fun x y hx hy => by rw [map_mul]; exact mul _ _ hx hy)
        (fun x y hx hy => by rw [map_add]; exact add _ _ hx hy)

/-- A simultaneous centralizer condition, also valid with zero inputs. -/
theorem central_iff (z : power k R n) :
    z ∈ centre k R n ↔ ∀ (i : Fin (n+1)) (a : R), slot k R i a * z = z * slot k R i a := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h i a => h (slot k R i a), fun h t => generate (P := fun x => x * z = z * x) t h ?_ ?_⟩
  · intro x y hx hy
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  · intro x y hx hy
    rw [add_mul, mul_add, hx, hy]

end CatLib.BimodulePowers
