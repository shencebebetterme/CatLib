/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:59:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaskColors
public import CatLib.FusionCategory.Frobenius.ProjectiveScalar
public import CatLib.FusionCategory.Frobenius.PrimeMotion

/-! # Identifying consecutive cuts across projectively inactive strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

def arc (w : Fin n → I) (i j : ℕ) := Hexagon.loop w (min i j) (max i j)

theorem arc_swap (w : Fin n → I) (i j : ℕ) : arc w i j = arc w j i := by
  rw [arc,arc,min_comm,max_comm]

theorem arc_val {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    (arc w i j).val = twist (strand n) i (j-i) := by
  rw [arc,min_eq_left ij,max_eq_right ij,Hexagon.loop_val ij jn]

theorem arc_disk {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : DiskTwist (arc w i j).val := by
  unfold arc
  rw [Hexagon.loop_val min_le_max (by omega)]
  exact interval_twist _ _ _ (by omega)

def edge (i j : ℕ) := projectiveAction ρ (arc w i j)

theorem symm (i j : ℕ) : edge ρ i j = edge ρ j i := congrArg _ (arc_swap w i j)

def Same (i j : ℕ) := ∀ t ≤ n, edge ρ t i = edge ρ t j

def Idle (i : ℕ) := Same ρ i (i+1)

def Tail (k : ℕ) := ∀ i, k ≤ i → i < n → Idle ρ i

def Active (k : ℕ) := ∀ i, i < k → ¬ Idle ρ i

theorem inactive_iff : Motion.Inactive ρ ↔
    ∃ x y : Fin (n+1), Motion.Gap x y ∧ Same ρ x y := by
  have eq (x y t : Fin (n+1)) : Scalar (ordered ρ (Motion.step w x y t)) ↔
      edge ρ t x = edge ρ t y := by
    rw [edge,edge,projective_eq]
    rfl
  constructor
  · rintro ⟨x,y,h,e⟩
    exact ⟨x,y,h,fun t ht => (eq x y ⟨t,by omega⟩).mp (e _)⟩
  rintro ⟨x,y,h,e⟩
  exact ⟨x,y,h,fun t => (eq x y t).mpr (e _ (by omega))⟩

theorem outside (active : Active ρ n) (off : Motion.Inactive ρ) : Same ρ n 0 := by
  obtain ⟨x,y,h,e⟩ := (inactive_iff ρ).mp off
  rcases h with ⟨lt,f⟩|⟨lt,f⟩
  · have := f ⟨x.val+1,by omega⟩
    have z : y.val = x.val+1 := by
      simp only [Fin.le_def] at this
      omega
    rw [z] at e
    exact (active x (by omega) e).elim
  have u := (f ⟨n,by omega⟩).1
  have v := (f ⟨0,by omega⟩).2
  simp only [Fin.le_def] at u v
  rwa [show x.val = n by omega,show y.val = 0 by omega] at e

variable {ρ} (tail : Tail ρ k)
include tail

theorem clamp {i : ℕ} (hi : i ≤ n) : Same ρ i (min i k) := by
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    rcases le_or_gt (i+1) k with h|h
    · rw [min_eq_left h]; exact fun _ _ => rfl
    intro t ht
    have e := ih (by omega) t ht
    rw [min_eq_right (by omega)] at e
    exact ((tail i (by omega) (by omega) t ht).symm.trans e).trans
      (by rw [min_eq_right h.le])

theorem shorten {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    edge ρ i j = edge ρ (min i k) (min j k) := by
  rw [clamp tail hj _ hi,symm ρ i,clamp tail hi _ (by omega),symm]

end CatLib.Frobenius.External.Profile
