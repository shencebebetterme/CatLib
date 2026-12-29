/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:47 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Basic

/-! # Determining a single entry of a recoupling table by a pentagon

Each step identifies a factor in a pentagon equation. All other
factors in its term have already been determined and are nonzero.
The other terms are known, possibly because one factor is zero.
A well-founded order on the cells then gives a uniqueness proof.
-/

@[expose] public section
namespace FSymbol.Pentagon

variable {S K : Type*}

abbrev Cell (S : Type*) := S × S × S × S × S × S

/-- The labels of two paths in a pentagon. -/
structure Entry (S : Type*) where
  a : S
  b : S
  c : S
  d : S
  e : S
  x : S
  p : S
  q : S
  t : S

namespace Entry

variable (u : Entry S)

def short₁ : Cell S := (u.x,u.c,u.d,u.e,u.p,u.q)
def short₂ : Cell S := (u.a,u.b,u.q,u.e,u.x,u.t)
def long₁ (i : S) : Cell S := (u.a,u.b,u.c,u.p,u.x,i)
def long₂ (i : S) : Cell S := (u.a,i,u.d,u.e,u.p,u.t)
def long₃ (i : S) : Cell S := (u.b,u.c,u.d,u.t,i,u.q)

def Holds [Fintype S] [CommSemiring K] (F : Cell S → K) : Prop :=
  F u.short₁ * F u.short₂ =
    ∑ i, F (u.long₁ i) * F (u.long₂ i) * F (u.long₃ i)

end Entry

/-- Read a table at a tuple of labels. -/
def atCell (F : S → S → S → S → S → S → K) (c : Cell S) : K :=
  F c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2

theorem holds [Fintype S] [CommSemiring K]
    {F : S → S → S → S → S → S → K} (h : Pentagon F) (u : Entry S) :
    u.Holds (atCell F) := h u.a u.b u.c u.d u.e u.x u.p u.q u.t

section
variable (order : Cell S → ℕ) (nonzero : Cell S → Bool) (s : Cell S)

abbrev Prior (a : Cell S) := order a < order s
abbrev KnownZero (a : Cell S) := Prior order s a ∧ nonzero a = false
abbrev KnownUnit (a : Cell S) := Prior order s a ∧ nonzero a = true

abbrev KnownPair (a b : Cell S) :=
  (Prior order s a ∧ Prior order s b) ∨
    KnownZero order nonzero s a ∨ KnownZero order nonzero s b

abbrev KnownTriple (a b c : Cell S) :=
  (Prior order s a ∧ Prior order s b ∧ Prior order s c) ∨
    KnownZero order nonzero s a ∨ KnownZero order nonzero s b ∨ KnownZero order nonzero s c

abbrev CancelPair (a b : Cell S) :=
  (a = s ∧ KnownUnit order nonzero s b) ∨ (b = s ∧ KnownUnit order nonzero s a)

abbrev CancelTriple (a b c : Cell S) :=
  (a = s ∧ KnownUnit order nonzero s b ∧ KnownUnit order nonzero s c) ∨
  (b = s ∧ KnownUnit order nonzero s a ∧ KnownUnit order nonzero s c) ∨
  (c = s ∧ KnownUnit order nonzero s a ∧ KnownUnit order nonzero s b)

/-- Either the two-step product or a single summand of the three-step
product contains the new unknown. -/
abbrev Determines (u : Entry S) :=
  (CancelPair order nonzero s u.short₁ u.short₂ ∧
    ∀ i, KnownTriple order nonzero s (u.long₁ i) (u.long₂ i) (u.long₃ i)) ∨
  (KnownPair order nonzero s u.short₁ u.short₂ ∧ ∃ i,
    CancelTriple order nonzero s (u.long₁ i) (u.long₂ i) (u.long₃ i) ∧
    ∀ j, j ≠ i → KnownTriple order nonzero s (u.long₁ j) (u.long₂ j) (u.long₃ j))

end

section
variable [Field K] {order : Cell S → ℕ} {nonzero : Cell S → Bool} {s : Cell S}
    {F G : Cell S → K} (nz : ∀ a, nonzero a = true ↔ G a ≠ 0)
    (prev : ∀ a, Prior order s a → F a = G a)

include nz prev

private theorem zero {a : Cell S} (h : KnownZero order nonzero s a) : F a = 0 ∧ G a = 0 := by
  have t : G a = 0 := by by_contra he; exact Bool.false_ne_true (h.2.symm.trans ((nz a).2 he))
  exact ⟨(prev a h.1).trans t,t⟩

private theorem pair {a b : Cell S} (h : KnownPair order nonzero s a b) :
    F a * F b = G a * G b := by
  rcases h with ⟨i,j⟩|i|j
  · rw [prev a i, prev b j]
  · simp [(zero nz prev i).1,(zero nz prev i).2]
  · simp [(zero nz prev j).1,(zero nz prev j).2]

private theorem triple {a b c : Cell S} (h : KnownTriple order nonzero s a b c) :
    F a * F b * F c = G a * G b * G c := by
  rcases h with ⟨i,j,k⟩|i|j|k
  · rw [prev a i,prev b j,prev c k]
  · simp [(zero nz prev i).1,(zero nz prev i).2]
  · simp [(zero nz prev j).1,(zero nz prev j).2]
  · simp [(zero nz prev k).1,(zero nz prev k).2]

private theorem cancelPair {a b : Cell S} (h : CancelPair order nonzero s a b)
    (e : F a * F b = G a * G b) : F s = G s := by
  rcases h with ⟨rfl,i⟩|⟨rfl,i⟩
  · rw [prev b i.1] at e
    exact mul_right_cancel₀ ((nz b).1 i.2) e
  · rw [prev a i.1] at e
    exact mul_left_cancel₀ ((nz a).1 i.2) e

private theorem cancelTriple {a b c : Cell S} (h : CancelTriple order nonzero s a b c)
    (e : F a * F b * F c = G a * G b * G c) : F s = G s := by
  rcases h with ⟨rfl,i,j⟩|⟨rfl,i,j⟩|⟨rfl,i,j⟩
  · rw [prev b i.1,prev c j.1] at e
    exact mul_right_cancel₀ ((nz b).1 i.2) (mul_right_cancel₀ ((nz c).1 j.2) e)
  · rw [prev a i.1,prev c j.1] at e
    exact mul_left_cancel₀ ((nz a).1 i.2) (mul_right_cancel₀ ((nz c).1 j.2) e)
  · rw [prev a i.1,prev b j.1] at e
    exact mul_left_cancel₀ (mul_ne_zero ((nz a).1 i.2) ((nz b).1 j.2)) e

theorem Determines.unique [Fintype S] {u : Entry S} (h : Determines order nonzero s u)
    (f : u.Holds F) (g : u.Holds G) : F s = G s := by
  classical
  rcases h with ⟨solve,known⟩|⟨known,i,solve,others⟩
  · apply cancelPair nz prev solve
    exact f.trans ((Finset.sum_congr rfl (fun j _ => triple nz prev (known j))).trans g.symm)
  apply cancelTriple nz prev solve
  have e := f.symm.trans ((pair nz prev known).trans g)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (f := fun j => G (u.long₁ j) * G (u.long₂ j) * G (u.long₃ j))
      _ (Finset.mem_univ i)] at e
  exact add_right_cancel (e.trans (congrArg (_ + ·)
    (Finset.sum_congr rfl (fun j hj => (triple nz prev
      (others j (Finset.mem_erase.mp hj).1)).symm))))

end
/-- Reconstruct the entire table from the rank-zero entries. Only the
chosen equations are required of the candidate table. -/
theorem determined [Field K] [Fintype S]
    {F G : S → S → S → S → S → S → K} (h : Pentagon F)
    (order : Cell S → ℕ) (step : Cell S → Entry S) (nonzero : Cell S → Bool)
    (nz : ∀ a, nonzero a = true ↔ atCell G a ≠ 0)
    (start : ∀ s, order s = 0 → atCell F s = atCell G s)
    (solve : ∀ s, order s ≠ 0 → Determines order nonzero s (step s) ∧
      (step s).Holds (atCell G)) : F = G := by
  have eq (a : Cell S) : atCell F a = atCell G a := by
    induction a using (measure order).wf.induction with
    | h a ih =>
      by_cases ha : order a = 0
      · exact start a ha
      obtain ⟨v,q⟩ := solve a ha
      exact v.unique nz ih (h.holds _) q
  funext a b c d x y
  exact eq (a,b,c,d,x,y)

end FSymbol.Pentagon
