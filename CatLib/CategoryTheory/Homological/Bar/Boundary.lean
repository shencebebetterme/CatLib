/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:24:25 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Lifting

/-! # Cocycles and boundaries for the unaugmented Hom complex

A primitive in degree zero is required to vanish, since the
augmentation has been omitted.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] {P Q : Augmented C}

variable (P) {Y : C}

/-- Boundary in the cochain complex with the augmentation omitted. -/
def Boundary (n : ℕ) (f : P.obj (n+1) ⟶ Y) : Prop :=
  ∃ b : P.obj n ⟶ Y, (n = 0 → b = 0) ∧ P.d n ≫ b = f

theorem boundary_zero (f : P.obj 1 ⟶ Y) : P.Boundary 0 f ↔ f = 0 := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [hb rfl, comp_zero]
  · rintro rfl
    exact ⟨0, fun _ => rfl, comp_zero⟩

theorem boundary_succ (n : ℕ) (f : P.obj (n+2) ⟶ Y) :
    P.Boundary (n+1) f ↔ ∃ b, P.d (n+1) ≫ b = f := by
  simp only [Boundary, Nat.succ_ne_zero, false_implies, true_and]

theorem boundary_isClosed {n : ℕ} {f : P.obj (n+1) ⟶ Y} (hf : P.Boundary n f) :
    P.d (n+1) ≫ f = 0 := by
  obtain ⟨b, _, rfl⟩ := hf
  rw [← assoc, P.square, zero_comp]

variable {P} {m : ℕ} {g : P.obj (m+1) ⟶ Q.obj 0}

/-- Composition with a lift preserves boundaries. -/
theorem Lifting.boundary (l : P.Lifting Q m g) (n : ℕ) {f : Q.obj (n+1) ⟶ Y}
    (hf : Q.Boundary n f) : P.Boundary (m+n) (l.compose n f) := by
  cases n with
  | zero =>
    rw [Q.boundary_zero] at hf
    exact ⟨0, fun _ => rfl, by rw [compose, hf, comp_zero, comp_zero]⟩
  | succ n =>
    obtain ⟨b, rfl⟩ := (Q.boundary_succ n f).mp hf
    exact ⟨l.map n ≫ b, by simp, by
      change P.d (m+n+1) ≫ l.map n ≫ b = l.map (n+1) ≫ Q.d (n+1) ≫ b
      rw [← assoc, l.step, assoc]⟩

end CatLib.Augmented
