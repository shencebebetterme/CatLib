/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:40:44 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Permutations

/-! # The exact range of the printed preservation claim

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001),
Proposition 2(3). For n = 0, 1 and 2 the top degree fails over each
nonzero commutative ground ring. The even-left action works throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Marked

variable (k : Type) [CommRing k] [Nontrivial k]

/-- Group algebra of the marked group. -/
abbrev algebra (n : ℕ) := A n ⋙ groupRing k

/-- Image under the displayed relation of the identity cochain. -/
def moved (n : ℕ) : (units (algebra k n)).obj ⦋n+1⦌ :=
  (basisUnits k (A n)).app _ (image n)

theorem obstruction {n : ℕ} (h : n < 3) :
    CommutativeTo n (algebra k n) ∧
    Cycle (units (algebra k n)) (1 : (units (algebra k n)).obj ⦋n+1⦌) ∧
    Related (units (algebra k n)) 1 (moved k n) ∧
    ¬ Cycle (units (algebra k n)) (moved k n) := by
  have t : Apart n (first n) (second n) ∧ ¬ Cycle (A n) (image n) := by
    match n with
    | 0 => exact ⟨zero,fail_zero⟩
    | 1 => exact ⟨one,fail_one⟩
    | 2 => exact ⟨two,fail_two⟩
    | _+3 => omega
  refine ⟨linearize k (commutative p q t.1), cycle_one _ _, ?_, ?_⟩
  · have e := map_related (basisUnits k (A n)) (related n)
    rwa [map_one] at e
  · exact fun e => t.2 ((map_cycle_iff (basisUnits k (A n))
      (basisUnits_injective k _ _) (image n)).mp e)

end Marked

variable (k : Type) [CommRing k] {m n : ℕ}

/-- Universal preservation in degree m+1, with the printed orders. -/
def Preserves (n m : ℕ) : Prop :=
  ∀ (E : CosimplicialObject (AlgCat.{0} k)), CommutativeTo n E →
    ∀ a b : (units E).obj ⦋m+1⦌, Cycle (units E) a → Related (units E) a b → Cycle (units E) b

/-- Within the range asserted by Proposition 2, precisely the three small top degrees fail. -/
theorem preserves_iff [Nontrivial k] (d : m ≤ n) :
    Preserves k n m ↔ m < n ∨ 3 ≤ n := by
  constructor
  · intro h
    by_contra e
    have h' : n < 3 := by omega
    obtain rfl : n = m := by omega
    obtain ⟨hc,ha,hb,hf⟩ := Marked.obstruction k h'
    exact hf (h _ hc _ _ ha hb)
  · intro e E h a b ha hb
    exact related_cycle (CommutativeTo.units h) d (by unfold cutoff; split <;> omega) ha hb

end CatLib.Cosimplicial
