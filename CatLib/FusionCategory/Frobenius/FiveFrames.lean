/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:03:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReachableFrames

/-! # The five adjacent frames of a pentagon -/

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

variable {T : Intervals G n} {g h k : G}

/-- The two routes start at u and meet at z. The short route goes
through t and the long route through v and w. -/
structure Walk (T : Intervals G n) (f : FreePair) (a b c d : ℕ)
    (u v w z t : G) : Prop where
  reach : Reach T f u
  first : Step T f 0 a b c u v
  second : Step T f 0 a c d v w
  third : Step T f a b c d w z
  fourth : Step T f 0 b c d u t
  fifth : Step T f 0 a b d t z

local notation "P" => split T f
local notation "R" => rotation T f

theorem Coherent.walk (s : Coherent T f) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (cd : c < d) (dn : d ≤ n) :
    ∃ u v w z t, Walk T f a b c d u v w z t := by
  let u := P 0 c d * (P 0 b c * P 0 a b)
  let v := P 0 c d * (P a b c * P 0 a c)
  let w := P a b c * (P a c d * P 0 a d)
  let z := R a b c d * w
  let t := P b c d * P 0 b d * P 0 a b
  have ac : a ≤ c := by omega
  have cn : c ≤ n := by omega
  have bn : b ≤ n := by omega
  have hb : 0 ≤ b := by omega
  have hc : 0 ≤ c := by omega
  have h₀ := Reach.interval s ha ab.le bn
  have h₁ := h₀.append (before ha.le) s (by omega : 0 < b) bc.le cn
  have h₂ : Reach T f u := h₁.append (Before.mul (before hb) (Before.mono (before ha.le) bc.le))
    s (by omega) cd.le dn
  have e₁ : v = R 0 a b c * u := by
    have e : Commute (R 0 a b c) (P 0 c d) :=
      (evaluate_commute (split_left le_rfl hb bc.le dn).symm (split_left ha.le ac le_rfl dn).symm _).symm
    unfold v u
    rw [s.regroup ha.le ab.le bc.le cn,mul_assoc (R 0 a b c),← mul_assoc _ (R 0 a b c),
      e.symm.eq,mul_assoc]
  have e₂ : w = R 0 a c d * v := by
    have e : Commute (R 0 a c d) (P a b c) :=
      (evaluate_commute (split_out ha.le ab.le le_rfl cn).symm (split_out le_rfl ab.le cd.le dn).symm _).symm
    have j : Commute (P a b c) (P 0 c d) :=
      (before (T := T) (f := f) (c := c) ab.le fun _ _ ij jc =>
        (split_left (Nat.zero_le _) ij jc dn).symm).symm
    unfold w v
    rw [s.regroup ha.le ac cd.le dn,← mul_assoc (P 0 c d),j.symm.eq,
      mul_assoc (P a b c) (P 0 c d),← mul_assoc (R 0 a c d),e.eq]
    simp only [mul_assoc]
  have e₄ : t = R 0 b c d * u := by
    unfold t u
    rw [s.regroup hb bc.le cd.le dn]
    simp only [mul_assoc]
  have e₅ : z = R 0 a b d * t := by
    unfold z
    rw [e₂,e₁,e₄,← mul_assoc (R 0 a b d),s.face ha ab bc cd dn]
    simp only [mul_assoc]
  have ub : Fixes T f 0 b u :=
    fixes_zero s bn ((split_left le_rfl hb bc.le dn).mul_right
      ((split_left le_rfl hb le_rfl cn).mul_right (split_out le_rfl ha.le le_rfl bn)))
  have uc : Fixes T f 0 c u :=
    fixes_zero s cn ((split_left le_rfl hc le_rfl dn).mul_right
      ((split_out le_rfl hb le_rfl cn).mul_right (split_out le_rfl ha.le bc.le cn)))
  have vac : Fixes T f a c v :=
    (Fixes.start.mul (split_out le_rfl ab.le le_rfl cn)).mul (split_left ha.le ac le_rfl dn)
  have vc : Fixes T f 0 c v := by
    rw [e₁]
    exact uc.mul (evaluate_commute (T.nested le_rfl hb bc.le cn)
      (T.nested ha.le ac le_rfl cn) _)
  have wad : Fixes T f a d w :=
    (Fixes.start.mul (split_out le_rfl ac le_rfl dn)).mul (split_out le_rfl ab.le cd.le dn)
  have wac : Fixes T f a c w := by
    rw [e₂]
    exact vac.mul (evaluate_commute (T.nested ha.le ac le_rfl cn).symm
      (T.nested le_rfl ac cd.le dn).symm _)
  have zad : Fixes T f a d z := wad.mul (evaluate_commute
    (T.nested le_rfl ac cd.le dn) (T.nested ab.le (by omega) le_rfl dn) _)
  have tb : Fixes T f 0 b t := by
    rw [e₄]
    exact ub.mul (evaluate_commute (T.nested le_rfl hb bc.le cn).symm
      (T.apart hb le_rfl (by omega) dn) _)
  have tbd : Fixes T f b d t := by
    unfold t
    rw [mul_assoc,← (split_common ha.le dn).eq]
    exact (Fixes.start.mul (split_right ha.le le_rfl (by omega) dn)).mul
      (split_out le_rfl bc.le le_rfl dn)
  have zbd : Fixes T f b d z := by
    rw [e₅]
    exact tbd.mul (evaluate_commute (T.apart hb le_rfl (by omega) dn).symm
      (T.nested ab.le (by omega) le_rfl dn).symm _)
  exact ⟨u,v,w,z,t,h₂,⟨ha,ab,bc,cn,ub,vac,e₁⟩,⟨ha,by omega,cd,dn,vc,wad,e₂⟩,
    ⟨ab,bc,cd,dn,wac,zbd,rfl⟩,⟨by omega,bc,cd,dn,uc,tbd,e₄⟩,
    ⟨ha,ab,by omega,dn,tb,zad,e₅⟩⟩

end Association

end CatLib.Frobenius.Growth
