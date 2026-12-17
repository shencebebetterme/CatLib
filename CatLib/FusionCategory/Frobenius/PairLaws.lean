/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:41:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCentral
public import CatLib.FusionCategory.Frobenius.FiveBoundary

/-! # The pair commutation laws for interval twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Sphere Disk.Cuts Boundary groupCohomology TwistQuotient Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S


namespace Chord

def bothEnds (n r : ℕ) (x y : S) := edge n r (min x y) (max x y)

theorem both_lt {x y : S} (h : x < y) : bothEnds n r x y = edge n r x y := by
  rw [bothEnds,min_eq_left h.le,max_eq_right h.le]

theorem both_swap (n r : ℕ) (x y : S) : bothEnds n r x y = bothEnds n r y x := by
  rw [bothEnds,min_comm,max_comm]; rfl

theorem both_self (n r : ℕ) (x : S) : bothEnds n r x x = 1 := by
  simp [bothEnds,edge]

variable (ok : S ⊆ Finset.Icc 1 n)
include ok

theorem both_period (x y : S) : bothEnds n r x y ^ r = 1 := by
  by_cases h : x = y
  · rw [h,both_self,one_pow]
  have e : min x y < max x y := by grind
  apply Subtype.ext
  rw [bothEnds,Subgroup.coe_pow,edge_val _ _ e,reorder_one]
  apply projection_period
  have lt : (min x y).val < (max x y).val := e
  have hi := (Finset.mem_Icc.mp (ok (max x y).property)).2
  rw [between_val lt hi]
  exact Disk.interval_twist _ _ _ (by omega)

theorem touching (x y z : S) : Commute (bothEnds n r x y) (bothEnds n r x z) := by
  by_cases a : x = y
  · rw [a,both_self]; exact Commute.one_left _
  by_cases b : x = z
  · rw [b,both_self]; exact Commute.one_right _
  have l : min x y < max x y := by grind
  have h : min x z < max x z := by grind
  by_cases e : max x y ≤ min x z ∨ (min x y ≤ min x z ∧ max x z ≤ max x y)
  · exact separate ok l h e
  exact (separate ok h l (by grind)).symm

variable {G : Type} [Group G] (f : orderedMoving (n := n) r 1 S →* G)

theorem blocks (U W : S → Prop) (m : S)
    (_dis : ∀ x, U x → ¬ W x) (u : ¬ U m) (w : ¬ W m)
    (uw : ∀ x y, U x → W y → f (bothEnds n r x y) = 1)
    (um : ∀ x, U x → f (bothEnds n r x m) = 1) (wm : ∀ y, W y → f (bothEnds n r y m) = 1)
    (a b c d : S) (ha : U a) (hb : U b) (hc : W c) (hd : W d) :
    Commute (f (bothEnds n r a b)) (f (bothEnds n r c d)) := by
  have sym (x y : S) : f (bothEnds n r x y) = f (bothEnds n r y x) := congrArg f (both_swap n r x y)
  have cross (U W : S → Prop) (u : ¬ U m) (w : ¬ W m)
      (uw : ∀ x y, U x → W y → f (bothEnds n r x y) = 1)
      (um : ∀ x, U x → f (bothEnds n r x m) = 1) (wm : ∀ y, W y → f (bothEnds n r y m) = 1)
      {i j k l : S} (ij : i < j) (jk : j < k) (kl : k < l)
      (a1 : U i) (a2 : W j) (a3 : U k) (a4 : W l) :
      Commute (f (bothEnds n r i k)) (f (bothEnds n r j l)) := by
    refine sparse_crossing (m := m) (T := fun x y : S => f (bothEnds n r x y)) ?_ ij jk kl (fun e => u (e.symm ▸ a1)) (fun e => w (e.symm ▸ a2))
      (fun e => u (e.symm ▸ a3)) (fun e => w (e.symm ▸ a4)) ?_
    · intro p q s t v pq qs st tv
      simp only [both_lt qs,both_lt st,both_lt (pq.trans qs),
        both_lt (qs.trans st),both_lt (st.trans tv),both_lt (pq.trans (qs.trans st)),
        both_lt (qs.trans (st.trans tv))]
      simpa only [map_mul,map_inv] using (five ok pq qs st tv).map f
    rintro p q ⟨lt,ne,ne',rfl|rfl|rfl|rfl|rfl,rfl|rfl|rfl|rfl|rfl⟩ <;>
      first | solve_by_elim only [uw,um,wm,a1,a2,a3,a4] |
        (rw [sym]; solve_by_elim only [uw,um,wm,a1,a2,a3,a4]) | order | grind only
  by_cases e : a = b
  · subst b; simp only [both_self,map_one]; exact Commute.one_left _
  by_cases g : c = d
  · subst d; simp only [both_self,map_one]; exact Commute.one_right _
  have h (x y z t : S) (xy : x < y) (zt : z < t) (hx : U x) (hy : U y)
      (hz : W z) (ht : W t) : Commute (f (bothEnds n r x y)) (f (bothEnds n r z t)) := by
    by_cases ord : y ≤ z ∨ (x ≤ z ∧ t ≤ y)
    · simp only [both_lt xy,both_lt zt]; exact (separate ok xy zt ord).map f
    by_cases rev : t ≤ x ∨ (z ≤ x ∧ y ≤ t)
    · simp only [both_lt xy,both_lt zt]; exact ((separate ok zt xy rev).map f).symm
    rcases lt_or_ge x z with l|l
    · exact cross U W u w uw um wm l (by grind) (by grind) hx hz hy ht
    exact (cross W U w u (fun i j p q => (sym i j).trans (uw _ _ q p)) wm um
      (by grind) (by grind) (by grind) hz hx ht hy).symm
  rcases lt_or_gt_of_ne e with i|i <;> rcases lt_or_gt_of_ne g with j|j
  · exact h _ _ _ _ i j ha hb hc hd
  · rw [sym c d]; exact h _ _ _ _ i j ha hb hd hc
  · rw [sym a b]; exact h _ _ _ _ i j hb ha hc hd
  · rw [sym a b,sym c d]; exact h _ _ _ _ i j hb ha hd hc

def delta {E : Type} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ (orderedMoving (n := n) r 1 S) E) (x y : S) :=
  ρ (bothEnds n r x y) - 1

theorem laws {E : Type} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ (orderedMoving (n := n) r 1 S) E) (hr : 0 < r) :
    PairLaws (delta ρ) where
  symm x y := by rw [delta,delta,both_swap]
  diag x := by rw [delta,both_self,map_one,sub_self]
  period x y := ⟨r,hr,by rw [delta,sub_add_cancel,← map_pow,both_period ok,map_one]⟩
  touch x y z := (((touching ok x y z).map ρ).sub_left (Commute.one_left _)).sub_right
    (Commute.one_right _)
  blocks := by
    intro U W m dis um wm uw a b i j k l hi hj hk hl
    have one {x y : S} (e : delta ρ x y = 0) : ρ.toHomUnits (bothEnds n r x y) = 1 :=
      Units.ext (sub_eq_zero.mp e)
    have h := blocks ok ρ.toHomUnits U W m dis um wm (fun _ _ u w => one (uw _ _ u w))
      (fun _ t => one (a _ t)) (fun _ t => one (b _ t)) i j k l hi hj hk hl
    have c : Commute (ρ (bothEnds n r i j)) (ρ (bothEnds n r k l)) :=
      congrArg Units.val h.eq
    exact (c.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

end Chord
end CatLib.Frobenius.External
