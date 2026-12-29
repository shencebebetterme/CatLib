/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:52:17 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Denominators
public import Mathlib.Data.Fin.VecNotation

/-! # A finite sieve for the five simple dimensions

After removing the tensor unit, enumerate four ordered positive divisors of
the global dimension whose squares add up to its predecessor.
-/

@[expose] public section
namespace CatLib.RankFive.Integral

/-- The nonunit simple dimensions, in nondecreasing order. -/
structure Profile where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Profile.dims (p : Profile) : Fin 5 → ℕ := ![1,p.a,p.b,p.c,p.d]

def Profile.total (p : Profile) : ℕ := 1 + p.a^2 + p.b^2 + p.c^2 + p.d^2

/-- All possible profiles passing the divisibility and class-equation sieve. -/
def candidates : List Profile :=
  [⟨1,1,1,1⟩, ⟨1,1,1,2⟩, ⟨1,2,2,2⟩, ⟨1,1,1,4⟩,
   ⟨1,1,3,3⟩, ⟨1,2,3,3⟩, ⟨1,3,3,4⟩, ⟨1,3,3,5⟩,
   ⟨1,1,3,6⟩, ⟨2,2,3,6⟩, ⟨3,3,4,5⟩, ⟨1,2,6,6⟩,
   ⟨3,3,4,7⟩, ⟨1,2,2,10⟩, ⟨1,3,3,10⟩, ⟨2,2,6,9⟩,
   ⟨2,6,6,7⟩, ⟨4,5,7,7⟩, ⟨1,1,3,12⟩, ⟨1,3,5,12⟩,
   ⟨1,4,9,9⟩, ⟨1,2,3,15⟩, ⟨2,2,3,18⟩, ⟨1,3,3,20⟩,
   ⟨1,7,12,15⟩, ⟨5,5,12,15⟩, ⟨3,10,14,18⟩, ⟨3,3,11,28⟩,
   ⟨1,2,6,42⟩]

private def choices (D : ℕ) : List ℕ :=
  (List.range 43).filter fun k => 0 < k && k*k ≤ D && D % k == 0

private theorem mem_choices {D n : ℕ} (bound : D ≤ 1806) (h : 0 < n) (le : n^2 ≤ D)
    (dvd : n ∣ D) : n ∈ choices D := by
  have small : n < 43 := by
    by_contra! bad
    nlinarith
  simp [choices,small,h,Nat.mod_eq_zero_of_dvd dvd,← sq,le]

private def check (D : ℕ) : Bool :=
  let l := choices D
  l.all fun a => l.all fun b => a > b || l.all fun c => b > c || l.all fun d =>
    c > d || (Profile.mk a b c d).total != D || candidates.contains ⟨a,b,c,d⟩

set_option maxHeartbeats 2200000 in
private theorem profile_test : candidateTotals.all check = true := by decide +kernel

theorem possible_profile {a b c d : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (total : (Profile.mk a b c d).total ∈ candidateTotals)
    (da : a ∣ (Profile.mk a b c d).total) (db : b ∣ (Profile.mk a b c d).total)
    (dc : c ∣ (Profile.mk a b c d).total) (dd : d ∣ (Profile.mk a b c d).total) :
    Profile.mk a b c d ∈ candidates := by
  have small : candidateTotals.all (fun D => decide (D ≤ 1806)) = true := by decide +kernel
  have bound := of_decide_eq_true (List.all_eq_true.mp small _ total)
  have ma := mem_choices bound ha (by unfold Profile.total; dsimp; omega) da
  have mb := mem_choices bound (ha.trans_le hab) (by unfold Profile.total; dsimp; omega) db
  have mc := mem_choices bound (by omega) (by unfold Profile.total; dsimp; omega) dc
  have md := mem_choices bound (by omega) (by unfold Profile.total; dsimp; omega) dd
  have test := List.all_eq_true.mp profile_test _ total
  have a' := List.all_eq_true.mp test a ma
  have b' := List.all_eq_true.mp a' b mb
  simp only [not_lt_of_ge hab,decide_false,Bool.false_or] at b'
  have c' := List.all_eq_true.mp b' c mc
  simp only [not_lt_of_ge hbc,decide_false,Bool.false_or] at c'
  have d' := List.all_eq_true.mp c' d md
  simpa [List.contains_iff_mem,not_lt_of_ge hcd] using d'

end CatLib.RankFive.Integral
