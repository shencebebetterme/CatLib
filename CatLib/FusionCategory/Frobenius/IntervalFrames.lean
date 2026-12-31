/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:15:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslatedCrossings

/-! # Simultaneous coordinates for the two twists at each regrouping -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set Disk.Intervals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
variable {n a b c d e i j : ℕ}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {f : FreePair} {x y : G}

variable {T : Intervals G n}

def Fixes (T : Intervals G n) (f : FreePair) (i j : ℕ) (g : G) : Prop :=
  Commute (T.t i j) (g * (split T f 0 i j)⁻¹)

variable {g h : G}

omit [T2Space G] in
theorem Fixes.start : Fixes T f i j (split T f 0 i j) := by
  rw [Fixes,mul_inv_cancel]; exact Commute.one_right _

omit [T2Space G] in
theorem Fixes.mul (e : Fixes T f i j g) (d : Commute (T.t i j) h) :
    Fixes T f i j (h*g) := by
  rw [Fixes,mul_assoc]
  exact d.mul_right e

omit [T2Space G] in
theorem Fixes.linear {A : Type*} [Monoid A] (e : Fixes T f i j g)
    (ρ : G →* A) {u : A} (d : Commute (ρ (T.t i j)) (ρ (split T f 0 i j) * u)) :
    Commute (ρ (T.t i j)) (ρ g * u) := by
  have k := (Commute.map e ρ).mul_right d
  rwa [map_mul,mul_assoc,← mul_assoc (ρ (split T f 0 i j)⁻¹),← map_mul,inv_mul_cancel,
    map_one,one_mul] at k

theorem Fixes.extend (ij : i ≤ j) (jd : j ≤ d) (dn : d ≤ n) :
    Fixes T f i j (split T f 0 i d) := by
  induction d, jd using Nat.le_induction with
  | base => exact .start
  | succ d jd ih =>
    rw [split]
    split_ifs
    · exact (ih (by omega)).mul (Local.after (local_turn T ij (by omega)) le_rfl ij jd dn)
    have e : d = i := by omega
    have z := ih (by omega)
    rwa [split_short (by omega)] at z

theorem Fixes.lower (w : Coherent T f) (ai : a ≤ i) (ij : i ≤ j) (jd : j ≤ d)
    (dn : d ≤ n) : Fixes T f i j (split T f a i j * split T f 0 a d) := by
  let P := split T f 0 i j
  have m : P * (P⁻¹*T.t i j*P) = T.t i j * P := by group
  have v := Local.shift (local_turn T ij (jd.trans dn)) w ai ij jd dn m
  change split T f a i j * (split T f 0 a d * (P⁻¹*T.t i j*P)) = _ at v
  have k := congrArg (· * P⁻¹) v.symm
  unfold Fixes Commute SemiconjBy
  unfold P at *
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using k

def left (T : Intervals G n) (f : FreePair) (a b c d : ℕ) :=
  split T f a c d * split T f a b c * split T f 0 a d

def right (T : Intervals G n) (f : FreePair) (a b c d : ℕ) :=
  split T f b c d * split T f a b d * split T f 0 a d

theorem Coherent.edge (w : Coherent T f) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (dn : d ≤ n) :
    right T f a b c d = rotation T f a b c d * left T f a b c d := by
  rw [right,left,w.regroup ab bc cd dn]; simp only [mul_assoc]

theorem fixes_left (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (dn : d ≤ n) :
    Fixes T f a c (left T f a b c d) := by
  rw [left,mul_assoc]
  exact ((Fixes.extend (ab.trans bc) cd dn).mul (split_out le_rfl ab le_rfl (cd.trans dn))).mul
    (split_left le_rfl (ab.trans bc) le_rfl dn)

theorem Coherent.fixes_right (w : Coherent T f) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (dn : d ≤ n) :
    Fixes T f b d (right T f a b c d) := by
  rw [right,mul_assoc]
  exact (Fixes.lower w ab (bc.trans cd) le_rfl dn).mul (split_out le_rfl bc le_rfl dn)

end Association

end CatLib.Frobenius.Growth
