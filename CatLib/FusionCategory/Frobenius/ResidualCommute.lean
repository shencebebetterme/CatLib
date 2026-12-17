/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:51:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualBlock

/-! # An interval relation for five ordered endpoints

The first residual and the mirror of the second residual are
simultaneously conjugate to twists on disjoint blocks. Both words
use only the intervals between the original five endpoints.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

theorem Artin.mirror (H : Artin s N) : Artin s⁻¹ N where
  far i j h k := (H.far i j h k).inv_left.inv_right
  near i hi := by
    simpa only [Pi.inv_apply,mul_inv_rev,mul_assoc] using congrArg Inv.inv (H.near i hi)

private theorem mirror_wind (s : ℕ → G) (i m : ℕ) : wind s⁻¹ i m = (wind s i m)⁻¹ := by
  induction m generalizing i with
  | zero => simp [wind]
  | succ m ih => rw [wind,wind,ih]; simp only [Pi.inv_apply,mul_inv_rev,mul_assoc]

private theorem mirror_cross (s : ℕ → G) (i n m : ℕ) :
    cross s⁻¹ i n m = (sweep s i n m)⁻¹ := by
  have pass_inv (j l : ℕ) : pass s⁻¹ j l = (run s j l)⁻¹ := by
    induction l generalizing j with
    | zero => simp [run,pass]
    | succ l ih => rw [pass,run,ih,mul_inv_rev]; rfl
  induction m generalizing i with
  | zero => simp [cross,sweep]
  | succ m ih => rw [cross,sweep,ih,pass_inv,mul_inv_rev]

variable (H : Artin s N)
include H

theorem mirror_twist (i m : ℕ) (h : i+m ≤ N) : twist s⁻¹ i m = (twist s i m)⁻¹ := by
  induction m generalizing i with
  | zero => simp [twist]
  | succ m ih =>
    rw [twist,twist,ih _ (by omega),mirror_wind,(wind_twist H i m m (by omega) le_rfl).symm.eq,
      mul_inv_rev]

private theorem separate (i a c j b d : ℕ) (lo : i+a+c ≤ j) (hi : j+b+d ≤ N) :
    Commute (residual s i a 0 c) (residual s⁻¹ j b 0 d) := by
  have aux (k l) (hk : k+l ≤ j) : Commute (twist s k l) (residual s⁻¹ j b 0 d) := by
    have e (u v) (h : j ≤ u) (t : u+v ≤ N) :
        Commute (twist s k l) (twist s⁻¹ u v) := by
      rw [mirror_twist H _ _ t]
      exact (disjoint H k l u v t (by omega)).inv_right
    unfold residual
    exact (((e _ _ le_rfl (by omega)).inv_right.mul_right (e _ _ le_rfl (by omega))).mul_right
      (e _ _ (by omega) (by omega)).inv_right).mul_right (e _ _ (by omega) (by omega))
  unfold residual
  exact (((aux _ _ (by omega)).inv_left.mul_left (aux _ _ (by omega))).mul_left
    (aux _ _ (by omega)).inv_left).mul_left (aux _ _ (by omega))

theorem residual_commute (i a b c d : ℕ) (h : i+a+b+c+d ≤ N) :
    Commute
      ((twist s i (a+b))⁻¹ * twist s i (a+b+c) *
        (twist s (i+a) (b+c))⁻¹ * twist s (i+a) b)
      (twist s (i+a) (b+c) * (twist s (i+a) (b+c+d))⁻¹ *
        twist s (i+a+b) (c+d) * (twist s (i+a+b) c)⁻¹) := by
  have e : Commute (residual s i a b c) (residual s⁻¹ (i+a) b c d) := by
    rw [residual_right H _ _ _ _ (by omega),residual_left H.mirror _ _ _ _ h,mirror_cross,inv_inv]
    exact (separate H i a c (i+a+c) b d le_rfl (by omega)).map
      (MulAut.conj (sweep s (i+a) c b)).toMonoidHom
  unfold residual at e
  rw [mirror_twist H _ _ (by omega),mirror_twist H _ _ (by omega),
    mirror_twist H _ _ (by omega),mirror_twist H _ _ (by omega),inv_inv,inv_inv] at e
  exact e

end CatLib.Frobenius.Disk.Intervals
