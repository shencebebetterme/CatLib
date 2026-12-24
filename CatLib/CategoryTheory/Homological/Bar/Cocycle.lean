/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:26:46 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Boundary
public import CatLib.CategoryTheory.Homological.Bar.Class

/-! # Cocycle representatives for relative Ext
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] {P Q : Augmented C}

variable (P) (k : Type*) [CommRing k] [Linear k C] (Y : C) (n : ℕ)

/-- Cocycles, viewed as a submodule of the maps out of the resolution term. -/
abbrev cocycles : Submodule k (P.obj (n+1) ⟶ Y) :=
  CochainOf.cycles (P.differential k Y) n

theorem closed (f : P.cocycles k Y n) : P.d (n+1) ≫ f.val = 0 := f.property

/-- The linear quotient from cocycles onto the actual relative Ext object. -/
def classOf : P.cocycles k Y n →ₗ[k] (P.complex k Y).homology n :=
  CochainOf.classOf (P.differential k Y) (P.differential_sq k Y) n

theorem classOf_surjective : Function.Surjective (P.classOf k Y n) :=
  CochainOf.classOf_surjective _ _ _

theorem classOf_eq_zero (f : P.cocycles k Y n) :
    P.classOf k Y n f = 0 ↔ P.Boundary n f.val := by
  cases n with
  | zero =>
    rw [boundary_zero]
    exact CochainOf.zero_classOf_eq_zero _ (P.differential_sq k Y) f
  | succ n =>
    rw [boundary_succ]
    exact CochainOf.succ_classOf_eq_zero _ (P.differential_sq k Y) n f

theorem classOf_eq (f g : P.cocycles k Y n) :
    P.classOf k Y n f = P.classOf k Y n g ↔ P.Boundary n (f.val - g.val) := by
  rw [← sub_eq_zero, ← map_sub]
  exact P.classOf_eq_zero k Y n (f-g)

/-- Choose a cocycle representing the given class. -/
def representative (x : (P.complex k Y).homology n) : P.cocycles k Y n :=
  (P.classOf_surjective k Y n x).choose

@[simp]
theorem classOf_representative (x : (P.complex k Y).homology n) :
    P.classOf k Y n (P.representative k Y n x) = x :=
  (P.classOf_surjective k Y n x).choose_spec

/-- Every coboundary in positive degree represents zero. -/
theorem classOf_boundary (f : P.obj (n+1) ⟶ Y) :
    P.classOf k Y (n+1) ⟨P.d (n+1) ≫ f, by
      change P.d (n+2) ≫ P.d (n+1) ≫ f = 0
      rw [← assoc, P.square, zero_comp]⟩ = 0 :=
  (P.classOf_eq_zero k Y (n+1) _).mpr ⟨f, by simp, rfl⟩

end CatLib.Augmented
