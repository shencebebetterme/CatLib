/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:30:23 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Tensors


/-! # Ordered multiplication of the vertex labels

For each vertex choose a homomorphism into one target algebra. Apply
them to a pure tensor and multiply the results from left to right.
The images need not commute, so the result is initially only linear.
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

variable {S T : Type u} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- Combine two linear maps by multiplication in a common algebra. -/
def productMap {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] S) (g : N →ₗ[k] S) : (M ⊗[k] N) →ₗ[k] S :=
  TensorProduct.lift (((LinearMap.llcomp k N S S).flip g).comp
    ((LinearMap.mul k S).comp f))

theorem productMap_tmul {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] S) (g : N →ₗ[k] S) (x : M) (y : N) :
    productMap f g (x ⊗ₜ[k] y) = f x * g y := rfl

/-- Ordered multiplication along an arbitrary list of algebra maps. -/
def contract : {n : ℕ} → (Fin (n+1) → R →ₐ[k] S) → power k R n →ₗ[k] S
  | 0, r => (r 0).toLinearMap
  | _+1, r => productMap (r 0).toLinearMap (contract (fun j => r j.succ))

theorem contract_join (r : Fin (n+2) → R →ₐ[k] S) (a : R) (p : power k R n) :
    contract r (join a p) = r 0 a * contract (fun j => r j.succ) p := rfl

theorem contract_one (r : Fin (n+1) → R →ₐ[k] S) : contract r 1 = 1 := by
  induction n with
  | zero => exact map_one (r 0)
  | succ n ih =>
    rw [← join_one (n := n), contract_join, map_one, one_mul, ih]

theorem contract_slot (r : Fin (n+1) → R →ₐ[k] S) (i : Fin (n+1)) (a : R) :
    contract r (slot k R i a) = r i a := by
  induction n with
  | zero => rw [show i = 0 by exact Fin.ext (by omega)]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [slot_zero, contract_join, contract_one, mul_one]
    | succ i => rw [slot_succ, contract_join, map_one, one_mul, ih]

theorem contract_comp (r : Fin (n+1) → R →ₐ[k] S) (g : S →ₐ[k] T) (p : power k R n) :
    contract (fun i => g.comp (r i)) p = g (contract r p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction p using tensor_induction with
    | pure a p => rw [contract_join, contract_join, AlgHom.comp_apply, map_mul, ← ih]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem contract_id (p : power k R n) : contract (slot k R) p = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy => rw [map_add, hx, hy]
    | pure a p =>
      rw [contract_join]
      change slot k R 0 a * contract (fun i => rest.comp (slot k R i)) p = _
      rw [contract_comp, ih, split_join]

variable (k R) {m : ℕ}

/-- Put each source factor in its assigned target vertex. Multiple
assignments are multiplied in order and empty fibres contribute 1. -/
def push (f : Fin (n+1) → Fin (m+1)) : power k R n →ₗ[k] power k R m :=
  contract (fun i => slot k R (f i))

variable {k R}

theorem push_slot (f : Fin (n+1) → Fin (m+1)) (i : Fin (n+1)) (a : R) :
    push k R f (slot k R i a) = slot k R (f i) a := contract_slot _ i a

theorem push_join (f : Fin (n+2) → Fin (m+1)) (a : R) (p : power k R n) :
    push k R f (join a p) = slot k R (f 0) a * push k R (fun i => f i.succ) p := rfl

end CatLib.BimodulePowers
