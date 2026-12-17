/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:29:58 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Symmetrizer
import Mathlib.Tactic.Ring

/-!
# Trace recurrence for symmetrizers

For a cyclic trace with `tr(T f) = d tr(f)` and `tr(s ≫ T f) = q tr(f)`,
inserting a strand multiplies the unnormalized trace by `d + n*q`.
The choices `q = 1` and `q = -1` give the rising and falling products.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvolutiveCrossing
open CategoryTheory Preadditive
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {T : C ⥤ C} (s : InvolutiveCrossing T)
  [Preadditive C] [T.Additive] {k : Type*} [Field k] [Linear k C]
  (t : ∀ V : C, (V ⟶ V) →ₗ[k] k) (d q : k)

/-- The two closing rules for appending a free strand and a crossed strand. -/
structure TraceRules : Prop where
  cyclic {V : C} (a b : V ⟶ V) : t V (a ≫ b) = t V (b ≫ a)
  free {V : C} (a : V ⟶ V) : t (T.obj V) (T.map a) = d * t V a
  crossed {V : C} (a : T.obj V ⟶ T.obj V) :
    t _ (s.swap V ≫ T.map a) = q * t _ a

variable {s t d q}

/-- The same trace evaluates the sign-twisted crossing with the negative parameter. -/
theorem TraceRules.neg (h : s.TraceRules t d q) : s.neg.TraceRules t d (-q) where
  cyclic := h.cyclic
  free := h.free
  crossed a := by
    change t _ ((-s.swap _) ≫ T.map a) = _
    rw [neg_comp, map_neg, h.crossed, neg_mul]

theorem TraceRules.sum_succ (h : s.TraceRules t d q) (V : C) (n : ℕ) :
    t _ (s.sum V (n+1)) = (d + n * q) * t _ (s.sum V n) := by
  rw [sum]
  cases n with
  | zero => simp only [insert, Category.comp_id, h.free, Nat.cast_zero, zero_mul, add_zero]
  | succ n =>
    let A := s.sum V (n+1)
    let B := s.insert V n
    have e : A ≫ B = (n+1) • A := s.comp_insert V (𝟭 C) n A (s.sum_fixed V (n+1))
    rw [insert, comp_add, Category.comp_id, map_add, h.free, h.cyclic (T.map A),
      Category.assoc, ← T.map_comp, h.crossed, h.cyclic B A, e, map_nsmul, nsmul_eq_mul]
    dsimp only [A]
    ring

/-- Normalization changes the trace ratio to `(d + n*q)/(n+1)`. -/
theorem TraceRules.projector_succ [CharZero k] (h : s.TraceRules t d q) (V : C) (n : ℕ) :
    t _ (s.projector V k (n+1)) = (d + n * q) / (n+1) * t _ (s.projector V k n) := by
  rw [projector, projector, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h.sum_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, div_eq_mul_inv]
  ring

end CatLib.InvolutiveCrossing
