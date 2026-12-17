/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:51:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaskAction
public import CatLib.FusionCategory.Frobenius.CollisionTree

/-! # Deleting strands from an interval twist or an arbitrary disk twist -/

@[expose] public section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid BraidPadding Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {n k : ℕ} (p : Mask n k)

theorem wind_pure (i l : ℕ) (h : i+l < n) :
    endpointPerm n (wind (strand n) i l) = 1 := by
  induction l generalizing i with
  | zero => rw [wind,map_one]
  | succ l ih =>
    rw [wind,map_mul,map_mul,ih _ (by omega),mul_one,swap_perm _ (by omega)]
    simp

theorem cut_wind (i l : ℕ) (h : i+l < n) :
    p.cut (wind (strand n) i l) =
      if p.bit i = 1 then wind (strand k) (p.count i) (p.count (i+1+l)-p.count (i+1)) else 1 := by
  induction l generalizing i p with
  | zero => simp [wind]
  | succ l ih =>
    have hi : i+1 < n := by omega
    rw [wind,cut_mul,cut_mul,act_pure _ (wind_pure _ _ (by omega)),cut_strand _ hi,
      cut_strand _ hi,switch _ hi,ih _ _ (by omega),swap_right _ hi,swap_mid _ hi,
      swap_count _ hi (by omega),swap_count _ hi (by omega)]
    have eq : p.count (i+1+(l+1)) - p.count (i+1) =
        (p.count (i+1+1+l) - p.count (i+1+1)) + p.bit (i+1) := by
      have := p.mono (by omega : i+1+1 ≤ i+1+1+l)
      rw [show i+1+(l+1) = i+1+1+l by omega]
      have := p.next (i+1)
      omega
    rw [eq,move,cross]
    rcases p.small i with a|a <;> rcases p.small (i+1) with b|b <;> simp [a,b,wind]

theorem cut_twist (i l : ℕ) (h : i+l ≤ n) :
    p.cut (twist (strand n) i l) =
      twist (strand k) (p.count i) (p.count (i+l)-p.count i) := by
  induction l generalizing i with
  | zero => simp [twist]
  | succ l ih =>
    rw [twist,cut_mul,act_pure _ (wind_pure _ _ (by omega)),ih _ (by omega),
      cut_wind _ _ _ (by omega)]
    have eq : p.count (i+(l+1)) - p.count i =
        (p.count (i+1+l) - p.count (i+1)) + p.bit i := by
      have := p.mono (by omega : i+1 ≤ i+1+l)
      rw [show i+(l+1) = i+1+l by omega]
      have := p.next i
      omega
    rw [eq]
    rcases p.small i with a|a <;> simp [a,next,twist]

theorem cut_disk {g : GroupOn n} (h : DiskTwist g) : DiskTwist (p.cut g) := by
  obtain ⟨m,a,hm,rfl⟩ := External.disk_collision h
  rw [cut_conj _ (interval_twist n (n-m) m (by omega)).pure,cut_twist _ _ _ (by omega)]
  apply DiskTwist.conjugate
  apply interval_twist
  have := (p.act a⁻¹).bound (n-m+m)
  have := (p.act a⁻¹).bound (n-m)
  omega

end CatLib.Frobenius.Disk.Mask
