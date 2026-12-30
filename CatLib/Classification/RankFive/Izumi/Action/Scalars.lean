/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:22:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Normalization

/-! # All one-dimensional vertices of a normalized stabilizer are fixed -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Coeff
variable {u : Gauge}

theorem Fixes.thin (h : Fixes u) {a b c d x y : Label}
    (p : rule .six a b x ≤ 1) (q : rule .six x c d ≤ 1)
    (r : rule .six b c y ≤ 1) (s : rule .six a y d ≤ 1)
    (ne : entry a b c d x y 0 0 0 0 ≠ 0) :
    scalar u a b x * scalar u x c d = scalar u b c y * scalar u a y d := by
  apply mul_right_cancel₀ ne
  rw [mul_comm (scalar u b c y * _)]
  simpa [single_row p,single_row q,single_col r,single_col s] using
    h.equation a b c d x y 0 0 0 0

private theorem vacuum_pair {g : Label} (h : g ≠ 3) :
    entry 3 3 3 3 g 0 0 0 0 0 ≠ 0 ∧ entry 3 3 3 3 0 g 0 0 0 0 ≠ 0 := by
  have i : Legal 3 3 3 3 g 0 0 0 0 0 := by simp [Legal,rule,small h,(small h).ne]
  have j : Legal 3 3 3 3 0 g 0 0 0 0 := by simp [Legal,rule,small h,(small h).ne]
  rw [value_entry i,value_entry j]
  have ht : (t .six : ℂ) ≠ 0 := by exact_mod_cast (t_pos .six).ne'
  norm_num [numerator,small h,rot,value,Coeff.realPart,Coeff.ground,ht]

theorem Normalized.cup (n : Normalized u) (h : Fixes u) {g : Label} (p : g ≠ 3) :
    scalar u 3 3 g = 1 := by
  have e := h.thin (thin_right p 3 3) (thin_left p 3 3)
    (by decide) (by decide) (vacuum_pair p).1
  simpa [n.left g p,n.loop] using e

theorem Normalized.right (n : Normalized u) (h : Fixes u) {g : Label} (p : g ≠ 3) :
    scalar u 3 g 3 = 1 := by
  have e := h.thin (by decide) (by decide) (thin_right p 3 3)
    (thin_mid p 3 3) (vacuum_pair p).2
  simpa [n.loop,n.cup h p] using e.symm

theorem Normalized.pointed (n : Normalized u) (h : Fixes u) {a b x : Label}
    (ha : a ≠ 3) (hb : b ≠ 3) (hx : x ≠ 3) (m : 0 < rule .six a b x) :
    scalar u a b x = 1 := by
  have e : entry a b 3 3 x 3 0 0 0 0 ≠ 0 := by
    have l : Legal a b 3 3 x 3 0 0 0 0 :=
      ⟨m,by simp [rule,small hx],by simp [rule,small hb],by simp [rule,small ha]⟩
    rw [value_entry l]
    simp [numerator,small ha,small hb]
  simpa [n.left x hx,n.left b hb,n.left a ha] using
    h.thin (thin_left ha b x) (thin_left hx 3 3) (thin_left hb 3 3) (thin_left ha 3 3) e

theorem Normalized.trivial (n : Normalized u) (h : Fixes u) (a b c : Label)
    (p : ¬ (a = 3 ∧ b = 3 ∧ c = 3)) : vertex u a b c = 1 := by
  have m : rule .six a b c ≤ 1 := by
    rcases not_and_or.mp p with ha|p
    · exact thin_left ha _ _
    rcases not_and_or.mp p with hb|hc
    · exact thin_mid hb _ _
    · exact thin_right hc _ _
  ext i j
  rw [Matrix.one_apply]
  by_cases hi : rule .six a b c ≤ i.val
  · exact vertex_inactive i j hi
  have pos : 0 < rule .six a b c := by omega
  have zero : i = 0 := by omega
  subst i
  have s : scalar u a b c = 1 := by
    by_cases ha : a = 3
    · subst a
      by_cases hb : b = 3
      · subst b
        exact n.cup h (by simpa using p)
      · have hc : c = 3 := by
          by_contra neq
          simp [rule,small hb,(small neq).ne] at pos
        subst c
        exact n.right h hb
    by_cases hb : b = 3
    · subst b
      have hc : c = 3 := by
        by_contra neq
        simp [rule,small ha,(small neq).ne] at pos
      subst c
      exact n.left a ha
    have hc : c ≠ 3 := by
      rintro rfl
      have q := Nat.mod_lt (a.val+b.val) (by decide : 0 < 3)
      simp [rule,small ha,small hb,Ne.symm q.ne] at pos
    exact n.pointed h ha hb hc pos
  simp only [single_row m,s,eq_comm (a := j)]

end CatLib.IzumiXu.Action
