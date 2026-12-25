/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:14:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Square


/-! # Relations projecting onto arbitrary powers of x

The usual difference of powers identity produces a solution at P for
each power of x. Only the commutation of the two endomorphisms of D
is used to construct these solutions.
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

def tensor (a b : R) : P k R ⟶ D k R := a ⊗ₜ[k] b
def up (b : R) : P k R ⟶ Q k R := (1 : k) ⊗ₜ[k] b
def across (a : R) : P k R ⟶ W k R := a ⊗ₜ[k] (1 : k)

theorem up_first (b : R) : up k R b ≫ first k R = tensor k R 1 b := by
  change (algebraMap k R 1 * 1) ⊗ₜ[k] (b * 1) = _
  rw [map_one,mul_one,mul_one]
  rfl

theorem across_second (a : R) : across k R a ≫ second k R = tensor k R a 1 := by
  change (a * 1) ⊗ₜ[k] (algebraMap k R 1 * 1) = _
  rw [map_one,mul_one,mul_one]
  rfl

theorem commute (x : R) :
    left k R x ≫ diff k R x = diff k R x ≫ left k R x := by
  rw [diff,Preadditive.comp_sub,Preadditive.sub_comp]
  congr 1
  change (x * 1) ⊗ₜ[k] (1 * x) = (1 * x) ⊗ₜ[k] (x * 1)
  rw [mul_one,one_mul]

theorem tensor_left (a b x : R) :
    tensor k R a b ≫ left k R x = tensor k R (a * x) b := by
  change (a * x) ⊗ₜ[k] (b * 1) = _
  rw [mul_one]
  rfl

theorem tensor_right (a b x : R) :
    tensor k R a b ≫ right k R x = tensor k R a (b * x) := by
  change (a * 1) ⊗ₜ[k] (b * x) = _
  rw [mul_one]
  rfl

theorem telescope (x : R) (n : ℕ) :
    ∃ a : P k R ⟶ D k R,
      a ≫ diff k R x = tensor k R (x^n) 1 - tensor k R 1 (x^n) := by
  induction n with
  | zero => exact ⟨0,by rw [zero_comp,pow_zero,sub_self]⟩
  | succ n ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨a ≫ left k R x + tensor k R 1 (x^n),?_⟩
    rw [Preadditive.add_comp,assoc,commute,← assoc,e,Preadditive.sub_comp,
      diff,Preadditive.comp_sub,tensor_left,tensor_left,tensor_right,
      one_mul,pow_succ]
    abel

theorem at_P (x : R) (n : ℕ) :
    ∃ a : P k R ⟶ D k R, a ≫ diff k R x +
      up k R (x^n) ≫ first k R + (-across k R (x^n)) ≫ second k R = 0 := by
  obtain ⟨a,e⟩ := telescope k R x n
  refine ⟨a,?_⟩
  rw [Preadditive.neg_comp,up_first,across_second,e,sub_add_cancel,add_neg_cancel]

end Square

end CatLib.Kelly.Triangle
