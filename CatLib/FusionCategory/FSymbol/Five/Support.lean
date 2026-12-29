/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:24 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Symbols

/-!
# Detecting zeros and nonzeros in the pentagon

A pentagon cannot have exactly one nonzero monomial. To determine a
coefficient's support, assume the opposite and propagate this observation.
Each step records the signed index of the consequence (positive for
nonvanishing) and the pentagon at which its negation gives a single
nonzero term. A refutation ends by deriving nonvanishing of the constant
zero. Only the support is tested here, without a choice of gauge.
-/

@[expose] public section
namespace FSymbol.Five
open CatLib

structure Support where
  zeros : List ℕ
  nonzeros : List ℕ

namespace Support

def add (s : Support) (i : ℤ) : Support :=
  if i < 0 then ⟨i.natAbs :: s.zeros,s.nonzeros⟩ else ⟨s.zeros,i.natAbs :: s.nonzeros⟩

def deny (s : Support) (i : ℤ) : Support :=
  if i < 0 then ⟨s.zeros,i.natAbs :: s.nonzeros⟩ else ⟨i.natAbs :: s.zeros,s.nonzeros⟩

def vanishes (s : Support) (u : Triple) : Bool :=
  s.zeros.contains u.1 || s.zeros.contains u.2.1 || s.zeros.contains u.2.2

def survives (s : Support) (u : Triple) : Bool :=
  s.nonzeros.contains u.1 && s.nonzeros.contains u.2.1 && s.nonzeros.contains u.2.2

def unique (s : Support) : List Triple → Bool
  | [] => false
  | u :: l => (s.survives u && l.all s.vanishes) || (s.vanishes u && s.unique l)

def impossible (s : Support) (e : Equation) : Bool :=
  (s.nonzeros.contains e.left.1 && s.nonzeros.contains e.left.2 && e.right.all s.vanishes) ||
    ((s.zeros.contains e.left.1 || s.zeros.contains e.left.2) && s.unique e.right)

abbrev Trace := List (ℤ × ℕ)
abbrev Proof := List (ℤ × Trace)

variable (t : FusionTable 5)

def refutes : Support → Trace → Bool
  | s, [] => s.nonzeros.contains 0
  | s, (i,j) :: tail =>
    (s.deny i).impossible (equation t j) && refutes (s.add i) tail

def verifies : Support → Proof → Bool
  | _, [] => true
  | s, (i,r) :: tail => refutes t (s.deny i) r && verifies (s.add i) tail

/-- The accumulated support data in a sequence of deductions. -/
def extendBy (s : Support) (p : Proof) : Support :=
  p.foldl (fun u v => u.add v.1) s

variable {t}

def Holds (P : Solution t) (s : Support) : Prop :=
  (∀ i ∈ s.zeros, P.val i = 0) ∧ (∀ i ∈ s.nonzeros, P.val i ≠ 0)

namespace Holds

variable {P : Solution t} {s : Support} (h : s.Holds P)

include h

private theorem zero {u : Triple} (a : s.vanishes u = true) : P.term u = 0 := by
  simp only [vanishes,Bool.or_eq_true,List.contains_iff_mem] at a
  rcases a with (i|i)|i <;> simp [Solution.term,h.1 _ i]

private theorem all_zero {l : List Triple} (a : l.all s.vanishes = true) :
    (l.map P.term).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    simp only [List.map_cons,List.sum_cons,h.zero a.1,ih a.2,zero_add]

private theorem unique_ne {l : List Triple} (a : s.unique l = true) :
    (l.map P.term).sum ≠ 0 := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [unique,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at a
    rw [List.map_cons,List.sum_cons]
    rcases a with ⟨i,j⟩ | ⟨i,j⟩
    · rw [h.all_zero j,add_zero]
      simp only [survives,Bool.and_eq_true,List.contains_iff_mem] at i
      exact mul_ne_zero (mul_ne_zero (h.2 _ i.1.1) (h.2 _ i.1.2)) (h.2 _ i.2)
    · rw [h.zero i,zero_add]
      exact ih j

private theorem contradicts {j : ℕ} (e : s.impossible (equation t j) = true) : False := by
  have p := P.sparse j
  simp only [impossible,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at e
  rcases e with ⟨⟨i,k⟩,l⟩ | ⟨i|i,l⟩
  · exact mul_ne_zero (h.2 _ i) (h.2 _ k) (p.trans (h.all_zero l))
  · exact h.unique_ne l (by rw [← p,h.1 _ i,zero_mul])
  · exact h.unique_ne l (by rw [← p,h.1 _ i,mul_zero])

private theorem extend {i : ℤ} (c : ¬ (s.deny i).Holds P) : (s.add i).Holds P := by
  unfold deny at c
  unfold add
  split_ifs at c ⊢
  · refine ⟨?_,h.2⟩
    rw [List.forall_mem_cons]
    exact ⟨by by_contra nz; exact c ⟨h.1, List.forall_mem_cons.mpr ⟨nz,h.2⟩⟩,h.1⟩
  · refine ⟨h.1,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨fun z => c ⟨List.forall_mem_cons.mpr ⟨z,h.1⟩,h.2⟩,h.2⟩

private theorem contradiction_of_trace {r : Trace} (e : refutes t s r = true) : False := by
  induction r generalizing s with
  | nil =>
    rw [refutes,List.contains_iff_mem] at e
    exact h.2 _ e P.val_zero
  | cons u r ih =>
    obtain ⟨i,j⟩ := u
    rw [refutes,Bool.and_eq_true] at e
    exact ih (h.extend fun h' => h'.contradicts e.1) e.2

/-- Apply an ordered list of support deductions, each proved by contradiction. -/
theorem deduce {p : Proof} (e : verifies t s p = true) :
    (s.extendBy p).Holds P := by
  induction p generalizing s with
  | nil => exact h
  | cons u p ih =>
    obtain ⟨i,r⟩ := u
    rw [verifies,Bool.and_eq_true] at e
    exact ih (h.extend (i := i) fun c => c.contradiction_of_trace e.1) e.2

end Holds
end Support
end FSymbol.Five
