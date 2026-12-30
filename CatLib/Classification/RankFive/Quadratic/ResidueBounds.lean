/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:40:55 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.DistinctBounds
import Mathlib.Tactic.Linarith

/-!
# Repeated rational codegrees in the quadratic case

A repeated codegree need not give rational characters. On a self-dual
object the corresponding entries are real. Their power sums are
integers, and the second power sum has the parity of the first. These
constraints suffice for the moment obstruction, even when the three
complementary rows form a single orbit.
-/

@[expose] public section
namespace CatLib.RankFive.Quadratic
set_option maxRecDepth 5000
set_option maxHeartbeats 2300000

/-- Write `x` for the rational entry and `t,u` for the first two power
sums of the pair. Twice their third power sum is `3 t u − t³`. -/
def pairColumn (f h : ℕ) (x t u : ℤ) : Moments :=
  let a : ℤ := f
  let b : ℤ := h
  ⟨2*a*b, 2*(a*b-b-2*a), -2*(x*b+t*a), 2*(a*b-x^2*b-u*a),
    2*x^3*b + (3*t*u-t^3)*a⟩

def pairCases : List Spectrum :=
  [⟨3,5,5,12⟩,⟨3,5,5,13⟩,⟨3,5,5,17⟩,⟨3,6,6,12⟩,⟨4,5,5,8⟩,⟨4,6,6,5⟩,⟨6,5,5,5⟩]

/-- We use a zero of the rational row in the (4,6,6) case alone. -/
def Selected (f h : ℕ) (x : ℤ) : Prop := x = 0 ↔ f = 4 ∧ h = 6

instance (f h : ℕ) (x : ℤ) : Decidable (Selected f h x) := by
  unfold Selected
  infer_instance

private def pairMods (s : Spectrum) := if s.f = 3 then [2,3,9,13] else [3,5,8,9,16,25]

private theorem pair_check :
    pairCases.all (fun s => decide (s.f ≤ 6 ∧ s.h ≤ 6) &&
      (SymmetricInterval.interval 2).all (fun x => (SymmetricInterval.interval 4).all (fun t => (SymmetricInterval.interval 5).all (fun u =>
        decide (s.f ≤ x^2 ∨ ¬ Selected s.f s.h x ∨ u < 0 ∨ s.h ≤ u ∨ 2*u < t^2 ∨
          (t-u)%2 ≠ 0) || (pairColumn s.f s.h x t u).rejects s.c (pairMods s))))) = true := by
  decide +kernel

theorem pair_impossible {f h c : ℕ} (spec : (⟨f,h,h,c⟩ : Spectrum) ∈ pairCases)
    {x t u : ℤ} (xs : x^2 < f) (sel : Selected f h x) (up : 0 ≤ u)
    (ub : u < h) (cs : t^2 ≤ 2*u) (par : (t-u)%2 = 0)
    (adm : (pairColumn f h x t u).Admits c) : False := by
  have e := List.all_eq_true.mp pair_check _ spec
  rw [Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨hf,hh⟩,e⟩ := e
  change f ≤ 6 at hf
  change h ≤ 6 at hh
  have bx : x ∈ SymmetricInterval.interval 2 := by
    apply SymmetricInterval.mem_of_bounds <;> norm_num <;> by_contra! h <;> nlinarith [show (f : ℤ) ≤ 6 by omega]
  have bt : t ∈ SymmetricInterval.interval 4 := by
    apply SymmetricInterval.mem_of_bounds <;> norm_num <;> by_contra! h <;> nlinarith [show u ≤ 5 by omega]
  have bu : u ∈ SymmetricInterval.interval 5 := SymmetricInterval.mem_of_bounds (by omega) (by omega)
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e x bx) t bt) u bu
  rw [Bool.or_eq_true,decide_eq_true_eq] at q
  rcases q with (a|a|a|a|a|a)|a
  · exact xs.not_ge a
  · exact a sel
  · exact up.not_gt a
  · exact ub.not_ge a
  · exact cs.not_gt a
  · exact a par
  · exact adm.permits _ a

/-- When the three codegrees are equal we absorb the integral third
power sum into the unknown integer in the last moment. -/
def tripleColumn (f : ℕ) (t u : ℤ) : Moments := ⟨1, (f : ℤ)-3, -t, (f : ℤ)-u, 0⟩

def tripleCases : List Spectrum := [⟨5,5,5,5⟩,⟨6,6,6,5⟩]

private theorem triple_check :
    tripleCases.all (fun s => decide (s.f ≤ 6) &&
      (SymmetricInterval.interval 4).all (fun t => (SymmetricInterval.interval 5).all (fun u =>
        decide (u < 0 ∨ s.f ≤ u ∨ 3*u < t^2 ∨ (t-u)%2 ≠ 0) ||
          (tripleColumn s.f t u).rejects s.c [3,4,5,64]))) = true := by
  decide +kernel

theorem triple_impossible {f c : ℕ} (spec : (⟨f,f,f,c⟩ : Spectrum) ∈ tripleCases)
    {t u : ℤ} (up : 0 ≤ u) (ub : u < f) (cs : t^2 ≤ 3*u) (par : (t-u)%2 = 0)
    (adm : (tripleColumn f t u).Admits c) : False := by
  have e := List.all_eq_true.mp triple_check _ spec
  rw [Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨hf,e⟩ := e
  change f ≤ 6 at hf
  have bt : t ∈ SymmetricInterval.interval 4 := by
    apply SymmetricInterval.mem_of_bounds <;> norm_num <;> by_contra! h <;> nlinarith [show u ≤ 5 by omega]
  have bu : u ∈ SymmetricInterval.interval 5 := SymmetricInterval.mem_of_bounds (by omega) (by omega)
  have q := List.all_eq_true.mp (List.all_eq_true.mp e t bt) u bu
  rw [Bool.or_eq_true,decide_eq_true_eq] at q
  rcases q with (a|a|a|a)|a
  · exact up.not_gt a
  · exact ub.not_ge a
  · exact cs.not_gt a
  · exact a par
  · exact adm.permits _ a

end CatLib.RankFive.Quadratic
