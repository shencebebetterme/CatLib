/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:14:29 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Tests
public import CatLib.Modular.WZW.TypeE8Collision

/-! # The endpoints of an E₈ adjoint row

The first endpoint represents either the leading step or its affine
reflection. At the other endpoint only a pair of roots at the fork
may coincide. The adjoint character separates those pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {k : ℕ}
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "N" => E₈.shiftedLevel k

def Leading (a : L) (x : W) : Prop :=
  x.degree = a.degree + eps 0 ∨ E₈.level a.val = k ∧ x = closedLabel a

def Main (a : L) (i : Fin 120) (x : W) : Prop :=
  if i = 0 then Leading a x else x.degree = a.degree + eps i

def Twin (a : L) (i j : Fin 120) : Prop :=
  (((i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)) ∧ ∃ r, a.val = ![r,1,1,0,0,0,0,0]) ∨
  (i = 9 ∧ j = 6 ∧ a.val = ![1,2,0,0,0,0,0,0])

def Secondary (a : L) (i : Fin 120) (x : W) : Prop :=
  ∃ j : Fin 120, Twin a i j ∧ x.degree = a.degree + eps j

def Ends (a : L) (i : Fin 120) (x : W) : Prop :=
  Leading a x ∨ Main a i x ∨ Secondary a i x

def Allowed (a : L) (i : Fin 120) (x : W) (z : ℂ) : Prop :=
  Ends a i x ∨ Outside a i x ∧ RealNonpos z

theorem gap_nonneg (a : L) (i : Fin 120) : 0 ≤ gap a i := by
  rcases eq_or_ne i 0 with rfl|h
  · simp [gap]
  exact sub_nonneg.mpr (position_lt_top a i h).le

theorem gap_lt (a : L) (i : Fin 120) : gap a i < (N : ℕ) :=
  (sub_lt_self _ (position_positive a i)).trans (position_bound a 0)

theorem Leading.ratio_eq {a : L} {x : W} (h : Leading a x) : ratio a x = 1 := by
  rcases h with h|⟨h,rfl⟩
  · exact ratio_top a x h
  exact ratio_fold a h

theorem Leading.unique {a : L} {x w : W} (hx : Leading a x) (hw : Leading a w) : x = w := by
  have low (y : W) (h : y.degree = a.degree + eps 0) : E₈.level a.val < k := by
    have h' := level_eq_add a y 0 h
    rw [show stepLevel 0 = 2 from rfl] at h'
    have := y.property
    omega
  rcases hx with hx|⟨h,rfl⟩ <;> rcases hw with hw|⟨e,rfl⟩
  · exact Weight.degree_injective (hx.trans hw.symm)
  · exact ((low x hx).ne e).elim
  · exact ((low w hw).ne h).elim
  · rfl

theorem Main.ratio_eq {a : L} {i : Fin 120} {x : W} (h : Main a i x) :
    ratio a x = v k ^ (gap a i).toNat := by
  unfold Main at h
  split at h
  · subst i
    rw [h.ratio_eq]
    simp [gap]
  exact ratio_up a x i h (gap_nonneg a i)

theorem Main.unique {a : L} {i : Fin 120} {x w : W} (hx : Main a i x) (hw : Main a i w) :
    x = w := by
  unfold Main at hx hw
  split_ifs at hx hw
  · exact hx.unique hw
  exact Weight.degree_injective (hx.trans hw.symm)

theorem Twin.position_eq {a : L} {i j : Fin 120} (h : Twin a i j) :
    position a.val i = position a.val j := by
  rcases h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,r,e⟩|⟨rfl,rfl,e⟩
  · have ht := position_67 a
    norm_num [e] at ht ⊢
    omega
  · have ht := position_67 a
    norm_num [e] at ht ⊢
    omega
  · have ht := position_69 a
    norm_num [e] at ht ⊢
    omega

theorem Twin.unique {a : L} {i j t : Fin 120} (h : Twin a i j) (h' : Twin a i t) :
    j = t := by
  unfold Twin at *
  omega

theorem Secondary.ratio_eq {a : L} {i : Fin 120} {x : W} (h : Secondary a i x) :
    ratio a x = v k ^ (gap a i).toNat := by
  obtain ⟨j,hj,e⟩ := h
  rw [ratio_up a x j e (gap_nonneg a j)]
  simp only [gap,hj.position_eq]

theorem Twin.separate (hk : 2 ≤ k) {a : L} {i j : Fin 120} (h : Twin a i j)
    (x z : W) (hx : Main a i x) (hz : z.degree = a.degree + eps j) :
    (8 + ∑ m, y k x.val m) ≠ 8 + ∑ m, y k z.val m := by
  have hi : i ≠ 0 := by unfold Twin at h; omega
  rw [Main,ite_eq_right hi] at hx
  have e : E₈.probeValue k (adjoint hk).integrableModule x.val ≠
      E₈.probeValue k (adjoint hk).integrableModule z.val := by
    rcases h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,e⟩|⟨rfl,rfl,e⟩
    · exact vector_collision hk a x z 7 hx hz (Or.inl ⟨rfl,e⟩)
    · exact (vector_collision hk a z x 7 hz hx (Or.inl ⟨rfl,e⟩)).symm
    exact (vector_collision hk a z x 9 hz hx (Or.inr ⟨rfl,e⟩)).symm
  rwa [adjoint_probe,adjoint_probe] at e

theorem arc_row {hk : 2 ≤ k} {a : L} (r : Row hk a) (j : Fin 120)
    (hs : ∀ x, r.diff x ≠ 0 → Allowed a j x (r.diff x)) (x : W) :
    r.diff x = 0 := by
  obtain ⟨ho,hr,hi,hg⟩ := r.row_tests
  have h := gap_nonneg a j
  have hj := gap_lt a j
  have ends (w : W) (hw : Ends a j w) :
      ratio a w = v k ^ (0 : ℕ) ∨ ratio a w = v k ^ (gap a j).toNat := by
    rcases hw with ht|he|hh
    · exact Or.inl (ht.ratio_eq.trans (pow_zero _).symm)
    · exact Or.inr he.ratio_eq
    exact Or.inr hh.ratio_eq
  have supp := tests_arc_support r.diff (ratio a)
    (m := (N)) (q := v k) rfl (Nat.zero_le _) (by omega : (gap a j).toNat < (N))
    ho hr hi (Ends a j) ends hs
  refine tests_groups _ _ _ ho hr hg (v k ^ (gap a j).toNat)
    (Main a j) (Secondary a j) ?_ ?_ ?_ ?_ ?_ x
  · intro w hw he
    rcases supp w hw with ht|hs'
    · left
      by_cases hz : j = 0
      · simpa [Main,hz] using ht
      have pos : 0 < gap a j := sub_pos.mpr (position_lt_top a _ hz)
      exact ((v_primitive k).pow_ne_one_of_pos_of_lt (l := (gap a j).toNat)
        (by omega) (by omega) (he.symm.trans ht.ratio_eq)).elim
    exact hs'
  · have ht (w : W) (hw : r.diff w ≠ 0) (he : ratio a w ≠ v k ^ (gap a j).toNat) :
        Leading a w := by
      rcases supp w hw with ht|hs'|ht
      · exact ht
      · exact (he hs'.ratio_eq).elim
      exact (he ht.ratio_eq).elim
    exact fun u w hu hw eu ew => (ht u hu eu).unique (ht w hw ew)
  · exact fun _ _ hu hw => hu.unique hw
  · rintro u w ⟨i,hi,hu⟩ ⟨t,ht,hw⟩
    obtain rfl := hi.unique ht
    exact Weight.degree_injective (hu.trans hw.symm)
  rintro u w hu ⟨i,hi,hw⟩
  exact hi.separate hk u w hu hw

end CatLib.WZW.TypeE8
