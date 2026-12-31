/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:06:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedWords

/-! # Substitution and commuting factors in a profinite word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


theorem free_induction (P : FreePair → Prop) (z : FreePair) (closed : IsClosed {w | P w})
    (a : P first) (b : P second) (one : P 1)
    (mul : ∀ g h, P g → P h → P (g*h)) (inv : ∀ g, P g → P g⁻¹) : P z := by
  refine (incl_dense _).induction_on z closed fun g => ?_
  induction g using FreeGroup.induction_on with
  | one => rwa [map_one]
  | of i => fin_cases i <;> first | exact a | exact b
  | mul g h u v => rw [map_mul]; exact mul _ _ u v
  | inv_of i u => rw [map_inv]; exact inv _ u


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {f : FreePair} {x y c d : G}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem free_ext {a b : FreePair →ₜ* G} (u : a first = b first) (v : a second = b second)
    (z : FreePair) : a z = b z :=
  free_induction (fun w => a w = b w) z (isClosed_eq a.continuous b.continuous) u v
    (by rw [map_one,map_one]) (by intros; simp only [map_mul, *])
    (by intros; simp only [map_inv, *])

omit [T2Space G] in
theorem evaluate_map {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [T2Space H]
    (a : G →ₜ* H) (x y : G) (f : FreePair) :
    a (evaluate x y f) = evaluate (a x) (a y) f := by
  refine free_ext (a := a.comp (evaluate x y)) (b := evaluate (a x) (a y)) ?_ ?_ f <;> simp

theorem evaluate_commute (u : Commute c x) (v : Commute c y) (z : FreePair) :
    Commute c (evaluate x y z) := by
  refine free_induction (fun w => Commute c (evaluate x y w)) z
    (isClosed_eq (continuous_const.mul (evaluate x y).continuous)
      ((evaluate x y).continuous.mul continuous_const))
    (by simpa) (by simpa) (by rw [map_one]; exact Commute.one_right _) ?_ ?_
  · intro g h e d
    rw [map_mul]
    exact e.mul_right d
  intro g e
  rw [map_inv]
  exact e.inv_right

theorem evaluate_mul (u : Commute c x) (v : Commute c y) (a : Commute d x) (b : Commute d y)
    (z : FreePair) :
    evaluate (x*c) (y*d) z = evaluate x y z * evaluate c d z := by
  have k (g h : FreePair) : Commute (evaluate c d g) (evaluate x y h) :=
    (evaluate_commute (evaluate_commute u v h).symm (evaluate_commute a b h).symm g).symm
  refine free_induction (fun w => evaluate (x*c) (y*d) w = evaluate x y w * evaluate c d w) z
    (isClosed_eq (evaluate _ _).continuous ((evaluate _ _).continuous.mul (evaluate _ _).continuous))
    (by simp) (by simp) (by simp) ?_ ?_
  · intro g h e a
    rw [map_mul,map_mul,map_mul,e,a,mul_assoc,← mul_assoc (evaluate c d g),
      (k g h).eq,mul_assoc,mul_assoc]
  intro g e
  rw [map_inv,map_inv,map_inv,e,(k g g).symm.eq,mul_inv_rev]

theorem PentagonWord.drop (w : PentagonWord f)
    (u : Commute c x) (v : Commute c y) (a : Commute d x) (b : Commute d y)
    (e : Commute c d) :
    evaluate (x*c) (y*d) f = evaluate x y f := by
  have r := evaluate_mul (x := c) (y := 1) (c := 1) (d := d)
    (Commute.one_left _) (Commute.one_left _) e.symm (Commute.one_right _) f
  rw [mul_one,one_mul,w.left,w.right,one_mul] at r
  rw [evaluate_mul u v a b,r,mul_one]


theorem PentagonWord.drop_first (w : PentagonWord f)
    (u : Commute c x) (v : Commute c y) : evaluate (x*c) y f = evaluate x y f := by
  simpa using w.drop u v (Commute.one_left _) (Commute.one_left _) (Commute.one_right _)

theorem PentagonWord.drop_second (w : PentagonWord f)
    (u : Commute c x) (v : Commute c y) : evaluate x (y*c) f = evaluate x y f := by
  simpa using w.drop (Commute.one_left _) (Commute.one_left _) u v (Commute.one_left _)

end CatLib.Frobenius.Growth
