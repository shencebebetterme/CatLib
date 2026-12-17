/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:43:26 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Two orientations at each endpoint

In the orientation basis a cap pairs opposite signs. A change of
basis over ℂ takes this pairing and its inverse to the equality
pairing and copairing. In that basis every closed matching admits
the constant labeling.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open Matrix
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

structure Signs where
  ι : Type
  [finite : Fintype ι]
  zero : ι
  flip : ι → ι
  invol : Function.Involutive flip
  H : Matrix ι ι ℂ
  cup : ∀ x y, (∑ z, H z x * H (flip z) y) = if x = y then 1 else 0
  cap : ∀ x y, (∑ z, H x z * H y z) = if flip x = y then 1 else 0

attribute [instance] Signs.finite

namespace Signs

def empty : Signs where
  ι := Unit
  zero := ()
  flip := id
  invol _ := rfl
  H := of fun _ _ => 1
  cup := by intro x y; cases x; cases y; simp
  cap := by intro x y; cases x; cases y; simp

def bit : Signs where
  ι := Bool
  zero := false
  flip := Bool.not
  invol x := by cases x <;> rfl
  H := of fun x y =>
    if x then (if y then -Complex.I/2 else 1/2) else (if y then Complex.I else 1)
  cup := by
    intro x y
    cases x <;> cases y <;> norm_num [Fintype.sum_bool] <;>
      ring_nf
    all_goals norm_num
  cap := by
    intro x y
    cases x <;> cases y <;> norm_num [Fintype.sum_bool] <;>
      ring_nf
    all_goals norm_num

def pair (A B : Signs) : Signs where
  ι := A.ι × B.ι
  zero := (A.zero,B.zero)
  flip x := (A.flip x.1,B.flip x.2)
  invol x := Prod.ext (A.invol _) (B.invol _)
  H := A.H ⊗ₖ B.H
  cup := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    simp only [Fintype.sum_prod_type,kroneckerMap_apply]
    simp_rw [mul_mul_mul_comm (A.H _ x) (B.H _ y),← Finset.mul_sum,← Finset.sum_mul]
    rw [A.cup,B.cup]
    simp [Prod.ext_iff,ite_and]; split <;> simp_all
  cap := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    simp only [Fintype.sum_prod_type,kroneckerMap_apply]
    simp_rw [mul_mul_mul_comm (A.H x _) (B.H y _),← Finset.mul_sum,← Finset.sum_mul]
    rw [A.cap,B.cap]
    simp [Prod.ext_iff,ite_and]; split <;> simp_all

end Signs

end CatLib.Frobenius.Alexander
