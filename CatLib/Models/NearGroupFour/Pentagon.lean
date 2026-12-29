/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:07 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Translation
public import CatLib.FusionCategory.FusionMultiplicity.SparseSymbols

/-! # Orbit representatives for the order-four near-group pentagons

Translation first reduces the four inputs to the unit or X. When all
four inputs are X, each of the three fusions on the source side can be
normalized in sequence. At each step the mark kills either an invertible
label or the character of a multiplicity space, leaving the previous
choices fixed. This applies to both underlying groups.
-/

@[expose] public section
namespace CatLib.NearGroupFour.Translation

variable (s : Shape) {R : Type}

def standard (x : Fin 2) : Label := if x = 0 then 0 else 4

abbrev Normal (x : Label) (i : ℕ) := x.val % 4 = 0 ∧ i = 0

section
variable [Zero R] [Add R] (A : Arithmetic R)

abbrev withUnit : Prop :=
  ∀ a b c d, a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 →
    (A.symbols s).PentagonAt (standard a) (standard b) (standard c) (standard d)

abbrev reduced : Prop :=
  ∀ (x : Label) (i : Fin (rule s 4 4 x)), Normal x i →
    ∀ (p : Label) (j : Fin (rule s x 4 p)), Normal p j →
    ∀ (e : Label) (k : Fin (rule s p 4 e)), Normal e k →
    ∀ (z : Label) (l : Fin (rule s 4 4 z)) (t : Label) (m : Fin (rule s 4 z t))
      (n : Fin (rule s 4 t e)),
      (A.symbols s).leftNumerator 4 4 4 4 e x p z t i j k l m n =
        A.times A.scale ((A.symbols s).rightNumerator 4 4 4 4 e x p z t i j k l m n)

end

def pick (x : Label) (i : ℕ) : Mark :=
  if x.val < 4 then Fin.ofNat 4 x.val else Fin.ofNat 4 (s.minus 0 i)

theorem normalize : ∀ (a x : Label) (i : Fin (rule s a 4 x)),
    Normal (edge s 0 (pick s x i) x) (slot s 0 0 (pick s x i) a 4 x i) := by
  cases s <;> decide +kernel

theorem preserve : ∀ (a x : Label) (i : Fin (rule s a 4 x)), Normal x i →
    Normal (edge s 0 0 x) (slot s 0 0 0 a 4 x i) := by
  cases s <;> decide +kernel

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable [AddCommMonoid R] (A : Arithmetic R) (φ : (A.symbols s).PhaseAction (Fin 8))
    (first : ∀ v, (action s A).Face φ v 0 0 0)
    (second : ∀ v, (action s A).Face φ 0 v 0 0)
    (third : ∀ v, (action s A).Face φ 0 0 v 0)
    (last : ∀ v, (action s A).Face φ 0 0 0 v)
    (mixed : withUnit s A) (rep : reduced s A)

include last rep in
private theorem two_normal (x : Label) (i : Fin (rule s 4 4 x)) (p : Label)
    (j : Fin (rule s x 4 p)) (e : Label) (k : Fin (rule s p 4 e))
    (hi : Normal x i) (hj : Normal p j) :
    ∀ (z : Label) (l : Fin (rule s 4 4 z)) (t : Label)
      (m : Fin (rule s 4 z t)) (n : Fin (rule s 4 t e)),
      (A.symbols s).PentagonEntry 4 4 4 4 e x i p j k z l t m n := by
  intro z l t m n
  apply (action s A).transportEntry φ (last 0) (last (pick s e k)) (last _) (last _) (last _)
  exact rep _ _ (preserve s 4 x i hi) _ _ (preserve s x p j hj)
    _ _ (normalize s p e k) _ _ _ _ _

include third last rep in
private theorem one_normal (x : Label) (i : Fin (rule s 4 4 x)) (p : Label)
    (j : Fin (rule s x 4 p)) (e : Label) (k : Fin (rule s p 4 e))
    (hi : Normal x i) :
    ∀ (z : Label) (l : Fin (rule s 4 4 z)) (t : Label)
      (m : Fin (rule s 4 z t)) (n : Fin (rule s 4 t e)),
      (A.symbols s).PentagonEntry 4 4 4 4 e x i p j k z l t m n := by
  intro z l t m n
  apply (action s A).transportEntry φ (last (pick s p j)) (third _) (third _) (third _) (last 0)
  exact two_normal s A φ last rep _ _ _ _ _ _ (preserve s 4 x i hi) (normalize s x p j) _ _ _ _ _

include second third last rep in
private theorem all_X : (A.symbols s).PentagonAt 4 4 4 4 := by
  intro e x i p j k z l t m n
  apply (action s A).transportEntry φ (third (pick s x i)) (last 0) (second _) (second _) (third _)
  exact one_normal s A φ third last rep _ _ _ _ _ _ (normalize s 4 x i) _ _ _ _ _

include first second third last mixed rep in
/-- The two- and three-step recouplings agree on every multiplicity path. -/
theorem pentagon : (A.symbols s).Pentagon := by
  refine (action s A).of_orbits φ 0 standard ?_ ?_ first second third last ?_
  · change ∀ a, edge s 0 0 a = a
    cases s <;> decide +kernel
  · change ∀ a, ∃ u i, edge s u 0 a = standard i
    cases s <;> decide +kernel
  intro a b c d
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
  · exact mixed _ _ _ _ h
  push Not at h
  simp only [standard, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2]
  exact all_X s A φ second third last rep

end CatLib.NearGroupFour.Translation
