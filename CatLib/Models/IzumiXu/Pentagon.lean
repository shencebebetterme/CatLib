/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:43:44 +08:00
-/
module

public import CatLib.Models.IzumiXu.Faces
public import CatLib.Models.IzumiXu.Representatives
public import CatLib.Models.IzumiXu.UnitPentagon

/-! # The two C₃ near-group pentagons

Translation of a vertex preserves the pentagon, since the phases on
internal triangles cancel. First reduce the inputs to the unit and X.
On four X inputs we can translate the three successive vertices of
the source tree in order. At each step we normalize a group label
or a character, without disturbing the previous choices.
-/

@[expose] public section
namespace CatLib.IzumiXu
open FusionMultiplicity.IntegerSymbols

namespace Translation
variable (s : Branch)

def pick (x : Label) (i : ℕ) : Mark :=
  if x.val < 3 then Fin.ofNat 3 x.val else -(Fin.ofNat 3 i)

theorem normalize : ∀ (a x : Label) (i : Fin (rule s a 3 x)),
    Normal ((action s).edge 0 (pick x i) x)
      ((action s).slot 0 0 (pick x i) a 3 x i) := by
  cases s <;> decide +kernel

theorem preserve : ∀ (a x : Label) (i : Fin (rule s a 3 x)), Normal x i →
    Normal ((action s).edge 0 0 x) ((action s).slot 0 0 0 a 3 x i) := by
  cases s <;> decide +kernel

set_option maxHeartbeats 1200000

private theorem two_normal (x : Label) (i : Fin (rule s 3 3 x)) (p : Label)
    (j : Fin (rule s x 3 p)) (e : Label) (k : Fin (rule s p 3 e))
    (hi : Normal x i) (hj : Normal p j) :
    ∀ (z : Label) (l : Fin (rule s 3 3 z)) (t : Label)
      (m : Fin (rule s 3 z t)) (n : Fin (rule s 3 t e)),
      (symbols s).PentagonEntry 3 3 3 3 e x i p j k z l t m n := by
  intro z l t m n
  apply (action s).transportEntry (rotate s) (identity s) (last s (pick e k))
    (last s _) (last s _) (last s _)
  exact representatives s _ _ (preserve s 3 x i hi) _ _ (preserve s x p j hj)
    _ _ (normalize s p e k) _ _ _ _ _

private theorem one_normal (x : Label) (i : Fin (rule s 3 3 x)) (p : Label)
    (j : Fin (rule s x 3 p)) (e : Label) (k : Fin (rule s p 3 e))
    (hi : Normal x i) :
    ∀ (z : Label) (l : Fin (rule s 3 3 z)) (t : Label)
      (m : Fin (rule s 3 z t)) (n : Fin (rule s 3 t e)),
      (symbols s).PentagonEntry 3 3 3 3 e x i p j k z l t m n := by
  intro z l t m n
  apply (action s).transportEntry (rotate s) (last s (pick p j)) (third s _)
    (third s _) (third s _) (identity s)
  exact two_normal s _ _ _ _ _ _ (preserve s 3 x i hi) (normalize s x p j) _ _ _ _ _

theorem all_X : (symbols s).PentagonAt 3 3 3 3 := by
  intro e x i p j k z l t m n
  apply (action s).transportEntry (rotate s) (third s (pick x i)) (identity s)
    (second s _) (second s _) (third s _)
  exact one_normal s _ _ _ _ _ _ (normalize s 3 x i) _ _ _ _ _

theorem standard_inputs (a b c d : Fin 2) :
    (symbols s).PentagonAt (standard a) (standard b) (standard c) (standard d) := by
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
  · exact mixed s _ _ _ _ h
  push Not at h
  simp only [standard, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2]
  exact all_X s

end Translation

open Translation

/-- The five associativity maps agree on every multiplicity path. -/
theorem pentagon (s : Branch) : (symbols s).Pentagon :=
  (action s).of_orbits (rotate s) 0 standard (by cases s <;> decide +kernel)
    (by cases s <;> decide +kernel) (Translation.first s) (second s) (third s)
    (last s) (standard_inputs s)

end CatLib.IzumiXu
