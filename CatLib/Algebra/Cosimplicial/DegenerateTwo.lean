/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:17:46 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Preservation

/-! # Degeneracies of a multiplicative two-cocycle
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {A : CosimplicialObject GrpCat.{u}} {x : A.obj ⦋2⦌}

/-- Cancelling the central two faces after applying the middle codegeneracy. -/
theorem middle_degeneracy (h : Cycle A x) :
    A.δ 0 (A.σ 0 x) = A.δ 2 (A.σ 1 x) := by
  have e := congrArg (A.σ 1) ((cycle_two_iff A x).mp h)
  have p : A.σ 1 (A.δ 0 x) = A.δ 0 (A.σ 0 x) :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_of_le (n := 1) (i := 0) (j := 0) le_rfl) x
  have q : A.σ 1 (A.δ 3 x) = A.δ 2 (A.σ 1 x) :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_of_gt (n := 1) (i := 2) (j := 1) (by decide)) x
  have r : A.σ 1 (A.δ 1 x) = x :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_self (n := 2) (i := 1)) x
  have s : A.σ 1 (A.δ 2 x) = x :=
    ConcreteCategory.congr_hom (A.δ_comp_σ_succ (n := 2) (i := 1)) x
  rw [map_mul, map_mul, p, q, r, s] at e
  exact mul_right_cancel e

theorem degeneracies (h : Cycle A x) :
    A.σ 0 x = A.δ 1 (A.σ 0 (A.σ 0 x)) ∧
    A.σ 1 x = A.δ 0 (A.σ 0 (A.σ 0 x)) := by
  have e := middle_degeneracy h
  have p : A.σ 0 (A.σ 0 x) = A.σ 0 (A.σ 1 x) :=
    ConcreteCategory.congr_hom (A.σ_comp_σ (n := 0) (i := 0) (j := 0) le_rfl) x
  constructor
  · rw [p]
    have t := congrArg (A.σ 0) e
    have s : A.σ 0 (A.δ 0 (A.σ 0 x)) = A.σ 0 x :=
      ConcreteCategory.congr_hom (A.δ_comp_σ_self (n := 1) (i := 0)) _
    rw [s] at t
    exact t.trans (ConcreteCategory.congr_hom
      (A.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) _)
  · have t := congrArg (A.σ 1) e.symm
    have s : A.σ 1 (A.δ 2 (A.σ 1 x)) = A.σ 1 x :=
      ConcreteCategory.congr_hom (A.δ_comp_σ_succ (n := 1) (i := 1)) _
    rw [s] at t
    exact t.trans (ConcreteCategory.congr_hom
      (A.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) le_rfl) _)

end CatLib.Cosimplicial
