/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Subrings
public import CatLib.Models.RankThree.Tables
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

/-! # The two-object complement obstruction in rank five

In the proof of the proposition on proper fusion subcategories, the Ising and
half-E₆ based rings have rules g² = 1, gx = x and x² = 1 + g + mx,
with m = 0 and 2 respectively. Frobenius reciprocity makes the actions of g
and x symmetric on the two outside simples. Their product equations have no
nonnegative integral solution.
-/

@[expose] public section
namespace CatLib.RankFive

private theorem no_complement (m p q r a b c : ℕ) (hm : m = 0 ∨ m = 2)
    (hp : p*p + q*q = 1) (hr : q*q + r*r = 1)
    (hg : p*a + q*b = a) (hg' : p*b + q*c = b)
    (ha : a*a + b*b = 1 + p + m*a) (hb : a*b + b*c = q + m*b)
    (hc : b*b + c*c = 1 + r + m*c) : False := by
  have hp' : p ≤ 1 := by nlinarith
  have hq' : q ≤ 1 := by nlinarith
  have hr' : r ≤ 1 := by nlinarith
  have hm' : m ≤ 2 := by omega
  have ha' : a ≤ 2 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right a hh, Nat.mul_le_mul_right a hm']
  have hc' : c ≤ 2 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right c hh, Nat.mul_le_mul_right c hm']
  have hb' : b ≤ 2 := by
    by_contra! hh
    nlinarith [Nat.mul_self_le_mul_self hh, Nat.mul_le_mul_right a hm']
  interval_cases p <;> interval_cases q <;> interval_cases r <;>
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- With labels 0 = 1, 1 = g, 2 = x, the near-group rules of Ising and half-E₆
cannot extend to *any* rank-five fusion table. The proof does not use a model registry. -/
theorem no_nearGroup_subring {t : FusionTable 5} {d : Fin 5 → Fin 5}
    (laws : t.Laws 0 d) (m : ℕ) (hm : m = 0 ∨ m = 2)
    (dg : d 1 = 1) (dx : d 2 = 2)
    (gg : ∀ k, t 1 1 k = if k = 0 then 1 else 0)
    (gx : ∀ k, t 1 2 k = if k = 2 then 1 else 0)
    (xx : ∀ k, t 2 2 k = if k = 0 ∨ k = 1 then 1 else if k = 2 then m else 0) : False := by
  have unit := laws.leftUnit
  have gu := laws.rightUnit (1 : Fin 5)
  have xu := laws.rightUnit (2 : Fin 5)
  have gsym (j k) : t 1 j k = t 1 k j := by simpa [dg] using laws.reciprocity 1 j k
  have xsym (j k) : t 2 j k = t 2 k j := by simpa [dx] using laws.reciprocity 2 j k
  have xg (k) : t 2 1 k = if k = 2 then 1 else 0 := by
    rw [laws.dual_mul, dg, dx, gx]
    have inj := (show Function.Involutive d from laws.dual_involutive).injective
    have iff' : d k = 2 ↔ k = 2 := by
      exact (Iff.trans (by rw [dx] : d k = 2 ↔ d k = d 2) inj.eq_iff)
    simp only [iff']
  have swapG := gsym 4 3
  have swapX := xsym 4 3
  have outsideG (j : Fin 5) (hj : j = 3 ∨ j = 4) :
      t 1 j 0 = 0 ∧ t 1 j 1 = 0 ∧ t 1 j 2 = 0 := by
    rcases hj with rfl | rfl <;>
      simp [gsym _ 0, gsym _ 1, gsym _ 2, gu, gg, gx]
  have outsideX (j : Fin 5) (hj : j = 3 ∨ j = 4) :
      t 2 j 0 = 0 ∧ t 2 j 1 = 0 ∧ t 2 j 2 = 0 := by
    rcases hj with rfl | rfl <;>
      simp [xsym _ 0, xsym _ 1, xsym _ 2, xu, xg, xx]
  obtain ⟨g30, g31, g32⟩ := outsideG 3 (Or.inl rfl)
  obtain ⟨g40, g41, g42⟩ := outsideG 4 (Or.inr rfl)
  obtain ⟨x30, x31, x32⟩ := outsideX 3 (Or.inl rfl)
  obtain ⟨x40, x41, x42⟩ := outsideX 4 (Or.inr rfl)
  have assoc := laws.assoc
  have gg33 := (assoc 1 1 3 3).symm
  have gg44 := (assoc 1 1 4 4).symm
  have gx33 := (assoc 1 2 3 3).symm
  have gx43 := (assoc 1 2 4 3).symm
  have xx33 := (assoc 2 2 3 3).symm
  have xx34 := (assoc 2 2 3 4).symm
  have xx44 := (assoc 2 2 4 4).symm
  simp [Fin.sum_univ_succ, gg, gx, xx, unit, swapG, swapX, g30, g31, g32, g40, g41, g42,
    x30, x31, x32, x40, x41, x42, Nat.mul_comm]
    at gg33 gg44 gx33 gx43 xx33 xx34 xx44
  apply no_complement m (t 1 3 3) (t 1 3 4) (t 1 4 4) (t 2 3 3) (t 2 3 4) (t 2 4 4) hm
  all_goals first | assumption | rwa [Nat.add_assoc]

private def lab : Fin 3 → Fin 5 := ![0, 2, 1]

/-- The obstruction is invariant under the choice of the three subring labels. In the
rank-three paper's convention those labels are ordered as 1, x, g. -/
theorem excludes_ising_and_halfE6 {t : FusionTable 5} {d : Fin 5 → Fin 5} (h : t.Laws 0 d)
    (m : ℕ) (hm : m = 0 ∨ m = 2) : ¬ t.Contains (RankThree.selfDualTable 1 0 m 0) := by
  rintro ⟨f, f0, hf, inside, outside⟩
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair lab f (by decide) hf
  let T : FusionTable 5 := fun i j k => t (e i) (e j) (e k)
  let D := fun i => e.symm (d (e i))
  have e0 : e 0 = 0 := (he 0).trans f0
  have laws : T.Laws 0 D := by
    have h0 : e.symm 0 = 0 := e.symm_apply_eq.mpr e0.symm
    simpa only [h0] using h.relabel e
  have hin (a b c) : T (lab a) (lab b) (lab c) = RankThree.selfDualTable 1 0 m 0 a b c := by
    simpa [T, he] using inside a b c
  have hout (a b) (k : Fin 5) (hk : ∀ c, lab c ≠ k) : T (lab a) (lab b) k = 0 := by
    simp only [T, he]
    apply outside
    intro c
    rw [← he]
    exact fun hc => hk c (e.injective hc)
  have rules (a b : Fin 3) :
      T (lab a) (lab b) 0 = RankThree.selfDualTable 1 0 m 0 a b 0 ∧
      T (lab a) (lab b) 1 = RankThree.selfDualTable 1 0 m 0 a b 2 ∧
      T (lab a) (lab b) 2 = RankThree.selfDualTable 1 0 m 0 a b 1 ∧
      T (lab a) (lab b) 3 = 0 ∧ T (lab a) (lab b) 4 = 0 :=
    ⟨hin a b 0, hin a b 2, hin a b 1, hout a b 3 (by decide), hout a b 4 (by decide)⟩
  obtain ⟨g0, g1, g2, g3, g4⟩ := rules 2 2
  obtain ⟨a0, a1, a2, a3, a4⟩ := rules 2 1
  obtain ⟨x0, x1, x2, x3, x4⟩ := rules 1 1
  have dg : D 1 = 1 := by
    have hu := laws.coeff_unit 1 1
    change T 1 1 0 = 1 at g0
    by_contra hne; simp [hne, g0] at hu
  have dx : D 2 = 2 := by
    have hu := laws.coeff_unit 2 2
    change T 2 2 0 = 1 at x0
    by_contra hne; simp [hne, x0] at hu
  apply no_nearGroup_subring laws m hm dg dx
  all_goals intro k; fin_cases k <;> assumption

end CatLib.RankFive
