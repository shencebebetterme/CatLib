/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:13:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Components
public import CatLib.CategoryTheory.Linear.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Associator


/-! # A relation in the tensor square of the triangular category

Write the vertices in the order P = (s,s), Q = (s,t), W = (t,s),
D = (t,t). The row to D has entries x ⊗ 1 − 1 ⊗ x and the two
canonical arrows from Q and W. Evaluating at Q and multiplying
the tensor factors forces the Q component of a relation to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

open scoped TensorProduct

namespace Square
variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

abbrev L := LinearTensorProduct k (Vertex k R) (Vertex k R)
abbrev P : L k R := ⟨S k R,S k R⟩
abbrev Q : L k R := ⟨S k R,T k R⟩
abbrev W : L k R := ⟨T k R,S k R⟩
abbrev D : L k R := ⟨T k R,T k R⟩

def left (x : R) : D k R ⟶ D k R := x ⊗ₜ[k] (1 : R)
def right (x : R) : D k R ⟶ D k R := (1 : R) ⊗ₜ[k] x
def diff (x : R) : D k R ⟶ D k R := left k R x - right k R x
def first : Q k R ⟶ D k R := (1 : R) ⊗ₜ[k] (1 : R)
def second : W k R ⟶ D k R := (1 : R) ⊗ₜ[k] (1 : R)

theorem end_finite : Module.Finite k (P k R ⟶ P k R) :=
  Module.Finite.of_surjective (TensorProduct.lid k k).symm.toLinearMap
    (TensorProduct.lid k k).symm.surjective

theorem from_D (a : D k R ⟶ Q k R) : a = 0 :=
  Subsingleton.elim (α := PUnit.{u+1} ⊗[k] R) a 0

theorem from_W (a : W k R ⟶ Q k R) : a = 0 :=
  Subsingleton.elim (α := PUnit.{u+1} ⊗[k] R) a 0

theorem from_Q (a : Q k R ⟶ W k R) : a = 0 :=
  Subsingleton.elim (α := R ⊗[k] PUnit.{u+1}) a 0

def multiply : (Q k R ⟶ D k R) →ₗ[k] R := LinearMap.mul' k R

theorem kill (x : R) (a : Q k R ⟶ D k R) :
    multiply k R (a ≫ diff k R x) = 0 := by
  induction a using TensorProduct.inductionOn with
  | add a b u v => rw [Preadditive.add_comp,map_add,u,v,add_zero]
  | tmul a b =>
    rw [diff,Preadditive.comp_sub,map_sub]
    change R at a b
    change (a * x) * (b * 1) - (a * 1) * (b * x) = (0 : R)
    rw [mul_one,mul_one,mul_assoc,mul_comm x,sub_self]

def identify : (Q k R ⟶ Q k R) ≃ₗ[k] R := TensorProduct.lid k R

theorem recover (b : Q k R ⟶ Q k R) :
    multiply k R (b ≫ first k R) = identify k R b := by
  induction b using TensorProduct.inductionOn with
  | add a b u v => rw [Preadditive.add_comp,map_add,u,v,map_add]
  | tmul a b =>
    change k at a
    change R at b
    change (algebraMap k R a * 1) * (b * 1) = (a : k) • (b : R)
    rw [mul_one,mul_one,Algebra.smul_def]

theorem at_Q (x : R) (a : Q k R ⟶ D k R) (b : Q k R ⟶ Q k R)
    (c : Q k R ⟶ W k R)
    (e : a ≫ diff k R x + b ≫ first k R + c ≫ second k R = 0) : b = 0 := by
  rw [from_Q k R c,zero_comp,add_zero] at e
  apply (identify k R).injective
  simpa only [map_add,kill,recover,zero_add,map_zero] using congrArg (multiply k R) e

end Square

end CatLib.Kelly.Triangle
