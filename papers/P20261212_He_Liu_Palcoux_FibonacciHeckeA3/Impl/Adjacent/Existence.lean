/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Restriction

/-! # Existence of the induced actions from smaller lifts

At rank ten, the simple numbered 9 restricts to the requisite minimum
for both adjacent parabolics. Vertex 2 works for the endpoint pair.
At rank two, the minimum works for every parabolic. These constructions
do not require a classification of module categories over the parabolic.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-- The three proper standard parabolics on pairs of generators. -/
inductive Pair where
  | first | last | ends
  deriving DecidableEq

def Pair.labels : Pair → Finset (Fin 24)
  | .first => {0,1,2,4,6,9}
  | .last => {0,2,3,7,8,13}
  | .ends => {0,1,3,5}

theorem Pair.unit_mem (p : Pair) : 0 ∈ p.labels := by cases p <;> decide

theorem Pair.closed (p : Pair) :
    ∀ i ∈ p.labels, ∀ j ∈ p.labels, ∀ k, rank24.paths (word j) i k ≠ 0 → k ∈ p.labels := by
  cases p <;> decide +kernel

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

namespace Model

include unit sd fusion

/-- Any rank-two lift gives both rank-eight actions and the endpoint action. -/
theorem lifts_of_two (lift : r2.HasLift e) :
    r8.HasLift e ∧ r8'.HasLift e ∧ r12.HasLift e :=
  ⟨r2.transfer e unit sd fusion r8 _ (Pair.unit_mem .first) (Pair.closed .first)
      r2.root (by decide +kernel) lift,
   r2.transfer e unit sd fusion r8' _ (Pair.unit_mem .last) (Pair.closed .last)
      r2.root (by decide +kernel) lift,
   r2.transfer e unit sd fusion r12 _ (Pair.unit_mem .ends) (Pair.closed .ends)
      r2.root (by decide +kernel) lift⟩

/-- Any rank-four lift gives both rank-sixteen actions and the endpoint action. -/
theorem lifts_of_four (lift : r4.HasLift e) :
    r16.HasLift e ∧ r16'.HasLift e ∧ r12.HasLift e :=
  ⟨r4.transfer e unit sd fusion r16 _ (Pair.unit_mem .first) (Pair.closed .first)
      r4.root (by decide +kernel) lift,
   r4.transfer e unit sd fusion r16' _ (Pair.unit_mem .last) (Pair.closed .last)
      r4.root (by decide +kernel) lift,
   r4.transfer e unit sd fusion r12 _ (Pair.unit_mem .ends) (Pair.closed .ends)
      r4.root (by decide +kernel) lift⟩

/-- Theorem 9.1's lift gives all three larger parabolic actions. -/
theorem lifts_of_ten (lift : r10.HasLift e) :
    r16.HasLift e ∧ r16'.HasLift e ∧ r12.HasLift e :=
  ⟨r10.transfer e unit sd fusion r16 _ (Pair.unit_mem .first) (Pair.closed .first)
      (9 : Fin 10) (by decide +kernel) lift,
   r10.transfer e unit sd fusion r16' _ (Pair.unit_mem .last) (Pair.closed .last)
      (9 : Fin 10) (by decide +kernel) lift,
   r10.transfer e unit sd fusion r12 _ (Pair.unit_mem .ends) (Pair.closed .ends)
      (2 : Fin 10) (by decide +kernel) lift⟩

/-- Even without a chosen endpoint autoequivalence, a lift of either
rank-eight row gives a lift of the other one. -/
theorem eight_iff : r8.HasLift e ↔ r8'.HasLift e :=
  ⟨r8.transfer e unit sd fusion r8' _ (Pair.unit_mem .last) (Pair.closed .last)
      (6 : Fin 8) (by decide +kernel),
   r8'.transfer e unit sd fusion r8 _ (Pair.unit_mem .first) (Pair.closed .first)
      (6 : Fin 8) (by decide +kernel)⟩

/-- The corresponding transfer between the rank-sixteen rows. -/
theorem sixteen_iff : r16.HasLift e ↔ r16'.HasLift e :=
  ⟨r16.transfer e unit sd fusion r16' _ (Pair.unit_mem .last) (Pair.closed .last)
      (11 : Fin 16) (by decide +kernel),
   r16'.transfer e unit sd fusion r16 _ (Pair.unit_mem .first) (Pair.closed .first)
      (11 : Fin 16) (by decide +kernel)⟩

/-- All the expected labeled ranks occur once the three small exceptional
rows have been constructed. -/
theorem all_lifts_of_two_four_ten (a : r2.HasLift e) (b : r4.HasLift e) (c : r10.HasLift e)
    (r : Model) (ne : r ≠ .r6) : r.HasLift e := by
  obtain ⟨d, f, h⟩ := lifts_of_two e unit sd fusion a
  obtain ⟨i, j, _⟩ := lifts_of_ten e unit sd fusion c
  have t := hasLift_twenty_four e unit sd fusion
  cases r <;> first | assumption | contradiction

end Model
end CatLib.MoritaClassification.Actions
