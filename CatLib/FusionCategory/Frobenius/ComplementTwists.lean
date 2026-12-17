/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:10:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrandPass

/-! # Twists on the two sides of a separating circle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] {s : ℕ → G} {N i n : ℕ}

variable {L : Type*} [Group L] (φ : G →* L)

/-- It suffices to kill the full twist and the winding of the last strand. -/
theorem complementary (H : Artin s N) (ht : φ (twist s 0 N) = 1)
    (hw : φ (wind s 0 (N-1)) = 1) (k l : ℕ) (e : k+l = N) :
    φ (twist s 0 k) = φ (twist s k l) := by
  induction k generalizing l with
  | zero =>
    rw [Nat.zero_add] at e
    rw [twist,map_one,e,ht]
  | succ k ih =>
    have hk : 0+k < N := by omega
    have c := run_comm H 0 k l (by omega)
    rw [Nat.zero_add] at c
    have eq := wind_split s 0 k l
    rw [Nat.zero_add] at eq
    have h : φ (run s 0 k * wind s k l * pass s 0 k) = 1 := by
      rw [← eq,show k+l = N-1 by omega,hw]
    have em : wind s 0 k = run s 0 k * pass s 0 k := by
      simpa only [Nat.add_zero,wind,mul_one] using wind_split s 0 k 0
    rw [twist,← run_shift H 0 k hk,em,mul_assoc (run s 0 k * _),inv_mul_cancel_left,
      map_mul,map_mul,ih (l+1) (by omega),← map_mul,← map_mul,show twist s k (l+1) = twist s (k+1) l * wind s k l from rfl,
      ← mul_assoc,c.eq,mul_assoc,mul_assoc,map_mul,← mul_assoc,h,mul_one]

end CatLib.Frobenius.Disk.Intervals

namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding Intervals Sphere ColoredBraid
variable {n : ℕ}

abbrev outer (n : ℕ) := Subgroup.normalClosure {g : GroupOn n | OuterTwist g}
abbrev sphereMap (n : ℕ) := QuotientGroup.mk' (outer n)

theorem outer_one {g : GroupOn n} (h : OuterTwist g) : sphereMap n g = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h)

theorem outer_wind (n : ℕ) : sphereMap n (wind (strand n) 0 (n-1)) = 1 := by
  cases n with
  | zero => exact map_one _
  | succ n =>
    have hp := outer_one (OuterTwist.full (n+1))
    rw [fullTwist,map_mul,outer_one (.complement n),one_mul] at hp
    have e : Places (strand (n+1)) 0 (MonoidHom.id (GroupOn (n+1))) := by
      intro i
      rw [Nat.zero_add,strand,dite_eq_left (by omega)]
      rfl
    change sphereMap (n+1) (wind (strand (n+1)) 0 n) = 1
    rw [← e.wind_map]
    exact hp

theorem sphere_complement (k l : ℕ) (e : k+l = n) :
    sphereMap n (twist (strand n) 0 k) = sphereMap n (twist (strand n) k l) :=
  complementary _ (strand_artin _) (by rw [full_interval,outer_one (.full n)]) (outer_wind n) k l e

theorem colored_congr {I : Type*} {w : Fin n → I} (r : ℕ) (g h : stabilizer w)
    (e : sphereMap n g.val = sphereMap n h.val) :
    projection r _ g = projection r _ h := by
  have le : outer n ≤ (relations r (stabilizer w)).map (stabilizer w).subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨a,ha,hp⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨p,rfl⟩ := isConj_iff.mp hp
    have hd : OuterTwist (p*a*p⁻¹) := OuterTwist.conjugate ha p
    exact ⟨⟨_,pure_le_stabilizer w hd.disk.pure⟩,kill_outer r _ _ hd,rfl⟩
  apply QuotientGroup.eq.mpr
  obtain ⟨b,hb,he⟩ := le (QuotientGroup.eq.mp e)
  have : b = g⁻¹ * h := Subtype.ext he
  exact this ▸ hb

end CatLib.Frobenius.Disk
