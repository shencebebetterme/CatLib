/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:07:14 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.Lifting.CounitIdentities
public import CatLib.HopfAlgebra.AntipodeComultiplication

/-! # The two translations by an involutive character

Dual form of the input to Andruskiewitsch–Etingof–Gelaki 3.1.1.
For coordinate algebras the distinguished point is a character.
The two translations are transposes of left and right multiplication
by this character in the convolution algebra, even in infinite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra HopfAlgebra WithConv Module TensorProduct FiniteDual HopfLifting
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- A point of order dividing two in the group of characters. -/
structure ParityCharacter (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] where
  point : H →ₐ[k] k
  square : toConv point.toLinearMap * toConv point.toLinearMap = 1

namespace ParityCharacter
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : ParityCharacter k H)
local notation "D" => WithConv (Dual k H)
local notation "Z" => toConv z.point.toLinearMap
local notation "Δ" => comul (R := k) (A := H)
local notation "ε" => counit (R := k) (A := H)
local notation "S" => antipode k (A := H)

def left : H →ₐ[k] H := (onLeft z.point).comp (Bialgebra.comulAlgHom k H)

def right : H →ₐ[k] H := (onRight z.point).comp (Bialgebra.comulAlgHom k H)

/-- Conjugation by the point will be the parity on functions. -/
def parity : H →ₐ[k] H := z.left.comp z.right

theorem dual_ext (x y : H) (h : ∀ f : D, f.ofConv x = f.ofConv y) : x = y := by
  apply (Module.Free.chooseBasis k H).eval_injective
  exact LinearMap.ext fun f => h (toConv f)

theorem pair_ext {x y : H ⊗[k] H}
    (h : ∀ f g : D, pair f.ofConv g.ofConv x = pair f.ofConv g.ofConv y) : x = y :=
  FiniteDual.tensor_ext (fun f : D => f.ofConv) (fun f : D => f.ofConv)
    (dual_ext (k := k)) (dual_ext (k := k)) h

theorem dual_left (f : D) (x : H) : f.ofConv (z.left x) = ((Z) * f).ofConv x := by
  rw [← QuantumDouble.pair_comul k H]
  change f.ofConv (onLeft z.point ((Δ) x)) = _
  generalize (Δ) x = w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rw [onLeft_tmul,map_smul,pair_tmul]; rfl

theorem dual_right (f : D) (x : H) : f.ofConv (z.right x) = (f * (Z)).ofConv x := by
  rw [← QuantumDouble.pair_comul k H]
  change f.ofConv (onRight z.point ((Δ) x)) = _
  generalize (Δ) x = w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rw [onRight_tmul,map_smul,pair_tmul,smul_eq_mul,mul_comm]; rfl

@[simp] theorem left_left (x : H) : z.left (z.left x) = x := by
  apply dual_ext (k := k)
  intro f
  rw [dual_left,dual_left,← mul_assoc,z.square,one_mul]

@[simp] theorem right_right (x : H) : z.right (z.right x) = x := by
  apply dual_ext (k := k)
  intro f
  rw [dual_right,dual_right,mul_assoc,z.square,mul_one]

theorem commute (x : H) : z.right (z.left x) = z.left (z.right x) := by
  apply dual_ext (k := k)
  intro f
  rw [dual_right,dual_left,dual_left,dual_right,mul_assoc]

theorem parity_apply (x : H) : z.parity x = z.left (z.right x) := rfl

@[simp] theorem parity_parity (x : H) : z.parity (z.parity x) = x := by
  rw [parity_apply,parity_apply,commute,right_right,left_left]

@[simp] theorem counit_left (x : H) : (ε) (z.left x) = z.point x := by
  have e := z.dual_left 1 x
  rw [mul_one] at e
  exact e

@[simp] theorem counit_right (x : H) : (ε) (z.right x) = z.point x := by
  have e := z.dual_right 1 x
  rw [one_mul] at e
  exact e

@[simp] theorem point_left (x : H) : z.point (z.left x) = (ε) x := by
  rw [← counit_left,left_left]

@[simp] theorem point_right (x : H) : z.point (z.right x) = (ε) x := by
  rw [← counit_right,right_right]

@[simp] theorem counit_parity (x : H) : (ε) (z.parity x) = (ε) x := by
  rw [parity_apply,counit_left,point_right]

@[simp] theorem point_parity (x : H) : z.point (z.parity x) = z.point x := by
  rw [parity_apply,point_left,counit_right]

@[simp] theorem point_antipode (x : H) : z.point ((S) x) = z.point x := by
  let p := z.point.convPostcomp (C := H)
  have e : p (toConv (S)) * (Z) = 1 := by
    change p _ * p (toConv (LinearMap.id (R := k) (M := H))) = 1
    rw [← map_mul,LinearMap.antipode_mul_id,map_one]
  have eq : p (toConv (S)) = (Z) := by
    conv_lhs => rw [← mul_one (p _),← z.square,← mul_assoc,e,one_mul]
  exact congrArg (fun a : D => a.ofConv x) eq

end ParityCharacter
end CatLib
