/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:51:22 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Propagation
public import CatLib.FusionCategory.FSymbol.PentagonStep

/-!
# Reconstruction from a sparse set of recoupling coefficients

An entry can be determined even when its pentagon has several summands.
Only the other factors of its own term must be nonzero. This checker uses
`Pentagon.Determines.unique` with two levels, the entries already matched
and the remaining entries. It uses no information about the zero pattern
of the latter.
-/

@[expose] public section
namespace FSymbol.Five
open CatLib Pentagon

namespace Reconstruction

abbrev index (t : FusionTable 5) (a : Cell Label) :=
  tag t a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

def cell (i : ℕ) : Cell Label :=
  (digit i 100000, digit i 10000, digit i 1000, digit i 100, digit i 10, digit i 1)

def entry (i : ℕ) : Entry Label :=
  ⟨digit i 100000000, digit i 10000000, digit i 1000000, digit i 100000, digit i 10000,
    digit i 1000, digit i 100, digit i 10, digit i 1⟩

/-- A bit mask keeps membership tests independent of the length of the schedule. -/
def mask : List ℕ → ℕ
  | [] => 0
  | i :: tail => (1 <<< i) ||| mask tail

theorem mask_iff (i : ℕ) (s : List ℕ) : (mask s).testBit i = true ↔ i ∈ s := by
  induction s with
  | nil => simp [mask]
  | cons a l ih =>
    simp only [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := a)]

def level (t : FusionTable 5) (known : List ℕ) (a : Cell Label) : ℕ :=
  if (mask known).testBit (index t a) then 0 else 1

/-- Test forbidden zeros and certified nonzeros separately. -/
abbrev checks (t : FusionTable 5) (nz known : List ℕ) (s : Cell Label) (u : Entry Label) :=
  let r := level t known
  let n := fun a => (mask nz).testBit (index t a)
  let z := fun a => index t a != 0
  (CancelPair r n s u.short₁ u.short₂ ∧
    ∀ i, KnownTriple r z s (u.long₁ i) (u.long₂ i) (u.long₃ i)) ∨
  (KnownPair r z s u.short₁ u.short₂ ∧ ∃ i,
    CancelTriple r n s (u.long₁ i) (u.long₂ i) (u.long₃ i) ∧
    ∀ j, j ≠ i → KnownTriple r z s (u.long₁ j) (u.long₂ j) (u.long₃ j))

namespace Test

variable (t : FusionTable 5) (nz known : List ℕ) (s : Cell Label)

def prior (a : Cell Label) : Bool := decide (level t known a < level t known s)

def unit (a : Cell Label) : Bool :=
  prior t known s a && (mask nz).testBit (index t a)

def zero (a : Cell Label) : Bool :=
  prior t known s a && ! (index t a != 0)

def pair (a b : Cell Label) : Bool :=
  (prior t known s a && prior t known s b) || zero t known s a || zero t known s b

def triple (a b c : Cell Label) : Bool :=
  (prior t known s a && prior t known s b && prior t known s c) ||
    zero t known s a || zero t known s b || zero t known s c

def cancelPair (a b : Cell Label) : Bool :=
  (a == s && unit t nz known s b) || (b == s && unit t nz known s a)

def cancelTriple (a b c : Cell Label) : Bool :=
  (a == s && unit t nz known s b && unit t nz known s c) ||
  (b == s && unit t nz known s a && unit t nz known s c) ||
  (c == s && unit t nz known s a && unit t nz known s b)

def labels : List Label := [0,1,2,3,4]

def test (u : Entry Label) : Bool :=
  let ready j := triple t known s (u.long₁ j) (u.long₂ j) (u.long₃ j)
  (cancelPair t nz known s u.short₁ u.short₂ && labels.all ready) ||
  (pair t known s u.short₁ u.short₂ && labels.any fun i =>
    cancelTriple t nz known s (u.long₁ i) (u.long₂ i) (u.long₃ i) &&
    labels.all (fun j => j == i || ready j))

private theorem mem (i : Label) : i ∈ labels := (by decide : ∀ i : Label, i ∈ labels) i

theorem sound (u : Entry Label) (h : test t nz known s u = true) : checks t nz known s u := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,mem,
    true_implies,true_and,beq_iff_eq] at h
  have k {a b c} (p : triple t known s a b c = true) :
      KnownTriple (level t known) (fun j => index t j != 0) s a b c := by
    simpa only [triple,zero,prior,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,or_assoc,and_assoc] using p
  rcases h with ⟨p,h⟩|⟨p,i,f,h⟩
  · refine .inl ⟨?_,fun j => k (h j)⟩
    simpa only [cancelPair,unit,prior,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] using p
  · refine .inr ⟨?_,i,?_,fun j hj => k ((h j).resolve_left hj)⟩
    · simpa only [pair,zero,prior,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
        decide_eq_true_eq,or_assoc] using p
    · simpa only [CancelTriple,KnownUnit,Prior,cancelTriple,unit,prior,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
        decide_eq_true_eq,or_assoc,and_assoc] using f

end Test

def valid (t : FusionTable 5) (nz : List ℕ) : List ℕ → Schedule → Bool
  | _, [] => true
  | known, (i,j) :: rest =>
    decide (1 < i) && Test.test t nz known (cell i) (entry j) && valid t nz (i :: known) rest

variable {t : FusionTable 5} {nz known : List ℕ} {P Q : Solution t}

private theorem lookup (a : Cell Label) : Q.val (index t a) = atCell Q.F a := Q.val_tag ..

private theorem transfer {q : ℕ → ℂ} {s : Cell Label} {u : Entry Label}
    (h : checks t nz known s u) (zero : q 0 = 0)
    (ne : ∀ i ∈ nz, q i ≠ 0)
    {w : Cell Label → Bool} (ok : ∀ a, w a = true ↔ q (index t a) ≠ 0) :
    Determines (level t known) w s u := by
  let r := level t known
  let n := fun a => (mask nz).testBit (index t a)
  let z := fun a => index t a != 0
  have unit {a} (g : KnownUnit r n s a) : KnownUnit r w s a := by
    refine ⟨g.1,(ok a).mpr ?_⟩
    exact ne _ ((mask_iff _ _).mp g.2)
  have zero {a} (g : KnownZero r z s a) : KnownZero r w s a := by
    have v : index t a = 0 := by simpa [z] using g.2
    refine ⟨g.1, Bool.eq_false_iff.mpr (fun p => (ok a).mp p ?_)⟩
    rw [v,zero]
  have tri {a b c} (g : KnownTriple r z s a b c) : KnownTriple r w s a b c :=
    g.imp_right (Or.imp zero (Or.imp zero zero))
  rcases h with ⟨g,v⟩|⟨g,i,c,v⟩
  · exact .inl ⟨g.imp (And.imp_right unit) (And.imp_right unit), fun j => tri (v j)⟩
  · have f {a b} : KnownUnit r n s a ∧ KnownUnit r n s b →
        KnownUnit r w s a ∧ KnownUnit r w s b := And.imp unit unit
    exact .inr ⟨g.imp_right (Or.imp zero zero),i,
      c.imp (And.imp_right f) (Or.imp (And.imp_right f) (And.imp_right f)),
      fun j hj => tri (v j hj)⟩

private theorem step {i j : ℕ} {q : ℕ → ℂ} (zero : q 0 = 0)
    (ne : ∀ i ∈ nz, q i ≠ 0) (init : ∀ i ∈ known, P.val i = q i)
    (target : q (index t (cell i)) = q i)
    (eq : (entry j).Holds (fun a => q (index t a)))
    (hi : 1 < i) (h : checks t nz known (cell i) (entry j)) : P.val i = q i := by
  classical
  let w := fun a => decide (q (index t a) ≠ 0)
  have ok : ∀ a, w a = true ↔ q (index t a) ≠ 0 := fun _ => decide_eq_true_iff
  have prev (a) (g : Prior (level t known) (cell i) a) :
      atCell P.F a = q (index t a) := by
    rw [← lookup]
    apply init
    apply (mask_iff _ _).mp
    by_contra b
    simp only [Prior,level,ite_eq_right b] at g
    split at g <;> omega
  have v := (transfer h zero ne ok).unique ok prev (P.pentagon.holds _) eq
  rw [target] at v
  simp only [Solution.val,ite_eq_right (by omega : i ≠ 0),ite_eq_right hi.ne']
  exact v

/-- Compare a solution with a proposed formula on the selected cells.
The formula need only satisfy the pentagons used by the schedule. This
allows parameters to remain indeterminate during elimination. -/
theorem matched_on (steps : Schedule) (check : valid t nz known steps = true)
    (q : ℕ → ℂ) (zero : q 0 = 0)
    (targets : ∀ u ∈ steps, 1 < u.1 → q (index t (cell u.1)) = q u.1)
    (eq : ∀ u ∈ steps, (entry u.2).Holds (fun a => q (index t a)))
    (ne : ∀ i ∈ nz, q i ≠ 0) (init : ∀ i ∈ known, P.val i = q i) :
    ∀ i ∈ known ++ steps.map Prod.fst, P.val i = q i := by
  induction steps generalizing known with
  | nil => simpa using init
  | cons p tail ih =>
    obtain ⟨i,j⟩ := p
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at check
    rw [List.forall_mem_cons] at targets eq
    have v := step zero ne init (targets.1 check.1.1) eq.1 check.1.1
      (Test.sound _ _ _ _ _ check.1.2)
    have next := ih check.2 targets.2 eq.2 (List.forall_mem_cons.mpr ⟨v,init⟩)
    intro k hk
    apply next
    simp only [List.mem_append,List.map_cons,List.mem_cons] at hk ⊢
    tauto

theorem matched (steps : Schedule) (check : valid t nz known steps = true)
    (ne : ∀ i ∈ nz, Q.val i ≠ 0) (init : ∀ i ∈ known, P.val i = Q.val i) :
    ∀ i ∈ known ++ steps.map Prod.fst, P.val i = Q.val i := by
  refine matched_on steps check Q.val Q.val_zero ?_ ?_ ne init
  · intro u _ hi
    rw [lookup]
    simp only [Solution.val,ite_eq_right (by omega : u.1 ≠ 0),ite_eq_right hi.ne']
    rfl
  · intro u _
    rw [show (fun a => Q.val (index t a)) = atCell Q.F from funext lookup]
    exact Q.pentagon.holds _

/-- Check the support of a schedule through its characteristic function. -/
theorem coverage (h : ∀ a b c d x y,
    (mask known).testBit (tag t a b c d x y) = true) :
    ∀ a b c d x y, known.contains (tag t a b c d x y) = true :=
  fun a b c d x y => List.contains_iff_mem.mpr ((mask_iff _ _).mp (h a b c d x y))

end Reconstruction

/-- Reconstruct two rank-five solutions from the same initial entries by
successively cancelling terms in the pentagon. -/
theorem Solution.reconstruct {t : FusionTable 5} (P Q : Solution t)
    (nz seeds : List ℕ) (steps : Schedule)
    (check : Reconstruction.valid t nz seeds steps = true)
    (ne : ∀ i ∈ nz, Q.val i ≠ 0) (init : ∀ i ∈ seeds, P.val i = Q.val i)
    (cover : ∀ a b c d x y, (seeds ++ steps.map Prod.fst).contains (tag t a b c d x y) = true) :
    P.F = Q.F := by
  funext a b c d x y
  rw [← P.val_tag,← Q.val_tag]
  exact Reconstruction.matched steps check ne init _ (List.contains_iff_mem.mp (cover ..))

end FSymbol.Five
