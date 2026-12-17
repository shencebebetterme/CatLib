/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:02:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfileStabilizer
public import CatLib.FusionCategory.Frobenius.BraidReorder
public import CatLib.FusionCategory.Frobenius.IntervalExchange

/-! # Moving an inactive strand one position to the right -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover Forget
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

theorem side {x y : ℕ} (h : x ≤ y) (a : y ≤ x+1) (b : y ≤ n) : edge ρ x y = 1 := by
  have e : arc w x y = 1 := by
    apply Subtype.ext
    rw [arc_val h b]
    rcases (by omega : y-x = 0 ∨ y-x = 1) with e|e
    · rw [e]; rfl
    rw [e,twist_one]; rfl
  rw [edge,e,map_one]

variable {i : ℕ} (hi : i+1 < n)
local notation "s" => strand n i
local notation "τ" => permuted ρ (strand n i)

theorem permuted_edge (i x y : ℕ) : edge (permuted ρ (strand n i)) x y =
    projectiveAction ρ (reorder w (strand n i) (arc _ x y)) := by
  apply Units.ext
  apply LinearMap.ext
  intro X
  change ρ (reorder w _ _) * (X * ρ (reorder w (strand n i)
    ((arc _ x y)⁻¹))) = ρ _ * (X * ρ (reorder w _ _)⁻¹)
  rw [map_inv]

include hi

private theorem unchanged {x y : ℕ} (h : x ≤ y) (b : y ≤ n)
    (a : x ≠ i+1) (c : y ≠ i+1) : edge τ x y = edge ρ x y := by
  have t : Commute (strand n i) (twist (strand n) x (y-x)) := by
    by_cases d : i+1 < x
    · exact restrict_twist (strand_artin n) _ _ (by omega) _ fun j hj hj' =>
        (strand_artin n).far _ _ (by omega) (by omega)
    by_cases e : y ≤ i
    · exact restrict_twist (strand_artin n) _ _ (by omega) _ fun j hj hj' =>
        ((strand_artin n).far _ _ (by omega) hi).symm
    exact (twist_local (strand_artin n) x (y-x) i (by omega) (by omega) (by omega)).symm
  rw [permuted_edge,edge]
  apply congrArg
  apply Subtype.ext
  change s * (arc (order w s) x y).val * (s)⁻¹ = _
  rw [arc_val h b,arc_val h b,t.eq,mul_inv_cancel_right]

variable {ρ} (off : Idle ρ i)
include off

private theorem pair_one : edge ρ i (i+2) = 1 := by
  rw [symm,off _ (by omega),symm]
  exact side ρ (by omega) (by omega) hi

private theorem from_left {x : ℕ} (a : x ≤ i) : edge τ x (i+1) = edge ρ x (i+2) := by
  have e : reorder w (s) (arc _ x (i+1)) =
      arc w x i * ((arc w x (i+1))⁻¹ * arc w x (i+2) * (arc w i (i+2))⁻¹ * arc w i (i+1)) := by
    apply Subtype.ext
    change s * (arc (order w s) x (i+1)).val * (s)⁻¹ = _
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    repeat rw [arc_val (by omega) (by omega)]
    have t := right_exchange (strand_artin n) x (i-x) (by omega)
    rw [Intervals.residual,Nat.add_sub_of_le a] at t
    rw [show i+1-x = i-x+1 by omega,show i+2-x = i-x+1+1 by omega,
      show i+2-i = 1+1 by omega,show i+1-i = 1 by omega]
    exact t
  rw [permuted_edge,e]
  simp only [map_mul,map_inv,← show ∀ x y, edge ρ x y = projectiveAction ρ (arc w x y) from fun _ _ => rfl]
  rw [off x (by omega),pair_one hi off,side ρ (by omega : i ≤ i+1) le_rfl hi.le]
  group

private theorem from_right {x : ℕ} (a : i+2 ≤ x) (b : x ≤ n) :
    edge τ (i+1) x = edge ρ (i+2) x := by
  have e : reorder w (s) (arc _ (i+1) x) =
      arc w (i+2) x * ((arc w (i+1) x)⁻¹ * arc w i x) * (arc w i (i+2))⁻¹ := by
    apply Subtype.ext
    change s * (arc (order w s) (i+1) x).val * (s)⁻¹ = _
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    repeat rw [arc_val (by omega) (by omega)]
    rw [show x-(i+1) = x-(i+2)+1 by omega,show x-i = x-(i+2)+2 by omega,
      show i+2-i = 2 by omega]
    exact left_exchange (strand_artin n) i (x-(i+2)) (by omega)
  rw [permuted_edge,e]
  simp only [map_mul,map_inv,← show ∀ x y, edge ρ x y = projectiveAction ρ (arc w x y) from fun _ _ => rfl]
  rw [symm ρ i x,off x b,symm ρ x (i+1),pair_one hi off]
  group

def jump (i x : ℕ) := if x = i+1 then i+2 else x

theorem exchange {x y : ℕ} (a : x ≤ n) (b : y ≤ n) :
    edge τ x y = edge ρ (jump i x) (jump i y) := by
  have aux {u v : ℕ} (h : u ≤ v) (vn : v ≤ n) :
      edge τ u v = edge ρ (jump i u) (jump i v) := by
    unfold jump
    split_ifs with hu hv hv
    · rw [hu,hv,side _ le_rfl (by omega) (by omega),side _ le_rfl (by omega) hi]
    · rw [hu]; exact from_right hi off (by omega) vn
    · rw [hv]; exact from_left hi off (by omega)
    exact unchanged ρ hi h vn hu hv
  rcases le_total x y with l|l
  · exact aux l b
  rw [symm,symm ρ]
  exact aux l a

theorem shift : Idle τ (i+1) := by
  intro j hj
  rw [exchange hi off hj (by omega),exchange hi off hj (by omega)]
  simp [jump]

theorem keep_tail (lt : i+1 < k) (tail : Tail ρ k) : Tail τ k := by
  intro j hj jn t ht
  rw [exchange hi off ht (by omega),exchange hi off ht jn]
  rw [show jump i j = j from ite_eq_right (by omega),
    show jump i (j+1) = j+1 from ite_eq_right (by omega)]
  exact tail j hj jn _ (by unfold jump; split <;> omega)

end CatLib.Frobenius.External.Profile
