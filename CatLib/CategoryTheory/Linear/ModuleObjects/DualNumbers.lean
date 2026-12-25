/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:40:07 +08:00
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Dual numbers and tensoring the coefficient algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

open scoped TensorProduct DualNumber
open TrivSqZeroExt
namespace Dual
variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

def pair : (k × k) ≃ₗ[k] k[ε] where
  toFun x := (x.1,x.2)
  invFun x := (x.fst,x.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

scoped instance finite : Module.Finite k k[ε] := Module.Finite.equiv (pair k)
scoped instance projective : Module.Projective k k[ε] := Module.Projective.of_equiv (pair k)

def tensorEps {B : Type*} [CommRing B] [Algebra k B] (e : B) (he : e * e = 0) :
    A[ε] →ₐ[k] B ⊗[k] A :=
  DualNumber.lift ⟨(Algebra.TensorProduct.includeRight, e ⊗ₜ[k] (1 : A)),by
    change (e ⊗ₜ[k] (1 : A)) * (e ⊗ₜ[k] (1 : A)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, he, TensorProduct.zero_tmul],
    fun a => show _ * _ = _ * _ by
      change (e ⊗ₜ[k] (1 : A)) * (1 ⊗ₜ[k] a) = (1 ⊗ₜ[k] a) * (e ⊗ₜ[k] 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, one_mul, mul_one]⟩

private theorem tensorEps_apply {B : Type*} [CommRing B] [Algebra k B]
    (e : B) (he : e * e = 0) (x : A[ε]) :
    tensorEps k A e he x = 1 ⊗ₜ[k] x.fst + e ⊗ₜ[k] x.snd := by
  rw [tensorEps, DualNumber.lift_apply_apply]
  change ((1 : B) ⊗ₜ[k] x.fst) + ((1 : B) ⊗ₜ[k] x.snd) * (e ⊗ₜ[k] (1 : A)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Put the infinitesimal parameter in the first tensor factor. -/
def toTensor : A[ε] →ₐ[k] k[ε] ⊗[k] A :=
  tensorEps k A (ε : k[ε]) DualNumber.eps_mul_eps

theorem toTensor_apply (x : A[ε]) : toTensor k A x = 1 ⊗ₜ[k] x.fst + ε ⊗ₜ[k] x.snd :=
  tensorEps_apply k A (ε : k[ε]) DualNumber.eps_mul_eps x

def pick (l : k[ε] →ₗ[k] k) : k[ε] ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp (l.rTensor A)

theorem pick_tmul (l : k[ε] →ₗ[k] k) (a : k[ε]) (x : A) :
    pick k A l (a ⊗ₜ[k] x) = (l a) • x := rfl

theorem pick_toTensor (l : k[ε] →ₗ[k] k) (x : A[ε]) :
    pick k A l (toTensor k A x) = l 1 • x.fst + l ε • x.snd := by
  rw [toTensor_apply, map_add, pick_tmul, pick_tmul]

def fromTensor : k[ε] ⊗[k] A →ₗ[k] A[ε] where
  toFun x := (pick k A (fstHom k k k).toLinearMap x, pick k A (sndHom k k) x)
  map_add' _ _ := by apply TrivSqZeroExt.ext <;> simp
  map_smul' _ _ := by apply TrivSqZeroExt.ext <;> simp

theorem from_to (x : A[ε]) : fromTensor k A (toTensor k A x) = x := by
  apply TrivSqZeroExt.ext <;> simp [fromTensor, pick_toTensor]

theorem to_from (x : k[ε] ⊗[k] A) : toTensor k A (fromTensor k A x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [toTensor_apply]
    change ((1 : k[ε]) ⊗ₜ[k] (a.fst • x)) + ε ⊗ₜ[k] (a.snd • x) = _
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply TrivSqZeroExt.ext <;> simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Adjoining a central dual number to an arbitrary algebra is scalar extension. -/
def tensorEquiv : A[ε] ≃ₐ[k] k[ε] ⊗[k] A where
  __ := toTensor k A
  invFun := fromTensor k A
  left_inv := from_to k A
  right_inv := to_from k A

end Dual

end CatLib.ModuleObjects
