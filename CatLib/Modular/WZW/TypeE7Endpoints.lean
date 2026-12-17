/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:40:56 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Tests
public import CatLib.Modular.WZW.TypeE7Arc

/-! # Two endpoints and possible repeated phases in E₇ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

/-- Letters other than the chosen one that can share its phase. -/
def Twin (a : L) (i j : Fin 28) : Prop :=
  (i = 0 ∧ gap a j = ((N : ℕ) : ℤ)) ∨
  (((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 12 ∧ j = 6)) ∧
    position a.val j = position a.val i)

def Secondary (a : L) (i : Fin 28) (x : W) : Prop :=
  ∃ j : Fin 28, Twin a i j ∧ x.degree = a.degree + eps j

def Ends (a : L) (i : Fin 28) (x : W) : Prop :=
  x.degree = a.degree + eps 0 ∨ x.degree = a.degree + eps i ∨ Secondary a i x

def Allowed (a : L) (i : Fin 28) (x : W) (z : ℂ) : Prop :=
  Ends a i x ∨ Outside a i x ∧ RealNonpos z

theorem gap_nonneg (a : L) (i : Fin 28) : 0 ≤ gap a i := by
  rcases eq_or_ne i 0 with rfl|h
  · simp [gap]
  exact sub_nonneg.mpr (position_top a i h).1.le

theorem gap_lt (a : L) (h : a.val 6 < 5) (i : Fin 28) : gap a i < (N : ℕ) := by
  by_contra! e
  have := (position_wrap a i (by unfold gap at e; omega)).1
  omega

theorem Twin.ratio_eq {a : L} {i j : Fin 28} (h : Twin a i j)
    (x : W) (he : x.degree = a.degree + eps j) :
    ratio a x = v k ^ (gap a i).toNat := by
  rw [ratio_up a x j he (gap_nonneg a j)]
  rcases h with ⟨rfl,h⟩|⟨_,h⟩
  · rw [h,Int.toNat_natCast,(v_primitive k).pow_eq_one]
    simp [gap]
  simp [gap,h]

theorem Twin.unique {a : L} {i j t : Fin 28} (h : Twin a i j) (h' : Twin a i t) : j = t := by
  rcases h with ⟨h,e⟩|⟨h,_⟩ <;> rcases h' with ⟨h',e'⟩|⟨h',_⟩
  · unfold gap at e e'
    exact wrap_unique a j t (by omega) (by omega)
  all_goals omega

theorem Twin.separate {a : L} {i j : Fin 28} (h : Twin a i j)
    (x z : W) (hx : x.degree = a.degree + eps i) (hz : z.degree = a.degree + eps j) :
    (∑ m, y k x.val m) ≠ ∑ m, y k z.val m := by
  have he := (ratio_up a x i hx (gap_nonneg a i)).trans (h.ratio_eq z hz).symm
  rw [ratio_step a x i hx,ratio_step a z j hz] at he
  have e : letter k a.val i = letter k a.val j := by
    rw [div_eq_mul_inv,div_eq_mul_inv] at he
    exact inv_inj.mp (mul_left_cancel₀ (letter_ne_zero _ _ _) he)
  rcases h with ⟨hi,hj⟩|⟨hn,_⟩
  · unfold gap at hj
    exact vector_collision a x z i j hx hz e (Or.inl ⟨hi,(position_wrap a j (by omega)).2⟩)
  rcases hn with hn|hn|hn
  · exact vector_collision a x z i j hx hz e (Or.inr (Or.inl hn))
  · exact (vector_collision a z x j i hz hx e.symm (Or.inr (Or.inl hn.symm))).symm
  exact vector_collision a x z i j hx hz e (Or.inr (Or.inr hn))

theorem arc_row (a : L) (j : Fin 28) (hj : gap a j < (N : ℕ))
    {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (hs : ∀ x, probeDifference hk a (V) f x ≠ 0 →
      Allowed a j x (probeDifference hk a (V) f x)) (x : W) :
    probeDifference hk a (V) f x = 0 := by
  obtain ⟨ho,hr,hi,hg⟩ := row_tests hk a f e
  have h := gap_nonneg a j
  have ends (w : W) (hw : Ends a j w) :
      ratio a w = v k ^ (0 : ℕ) ∨ ratio a w = v k ^ (gap a j).toNat := by
    rcases hw with ht|he|⟨t,hh,he⟩
    · exact Or.inl ((ratio_top a w ht).trans (pow_zero _).symm)
    · exact Or.inr (ratio_up a w j he h)
    exact Or.inr (hh.ratio_eq w he)
  have supp := tests_arc_support (probeDifference hk a (V) f) (ratio a)
    (m := (N)) (q := v k) rfl (Nat.zero_le _) (by omega : (gap a j).toNat < (N))
    ho hr hi (Ends a j) ends hs
  refine tests_groups _ _ _ ho hr hg (v k ^ (gap a j).toNat)
    (fun w => w.degree = a.degree + eps j) (Secondary a j) ?_ ?_ ?_ ?_ ?_ x
  · intro w hw he
    rcases supp w hw with ht|hs'
    · left
      by_cases hz : j = 0
      · exact hz.symm ▸ ht
      have pos : 0 < gap a j := sub_pos.mpr (position_top a j hz).1
      exact ((v_primitive k).pow_ne_one_of_pos_of_lt (l := (gap a j).toNat)
        (by omega) (by omega) (he.symm.trans (ratio_top a w ht))).elim
    exact hs'
  · have ht (w : W) (hw : probeDifference hk a (V) f w ≠ 0)
        (he : ratio a w ≠ v k ^ (gap a j).toNat) : w.degree = a.degree + eps 0 := by
      rcases supp w hw with ht|hs'|⟨t,hh,ht⟩
      · exact ht
      · exact (he (ratio_up a w j hs' h)).elim
      exact (he (hh.ratio_eq w ht)).elim
    exact fun u w hu hw eu ew => Weight.degree_injective ((ht u hu eu).trans (ht w hw ew).symm)
  · exact fun _ _ hu hw => Weight.degree_injective (hu.trans hw.symm)
  · rintro u w ⟨i,hi,hu⟩ ⟨t,ht,hw⟩
    obtain rfl := hi.unique ht
    exact Weight.degree_injective (hu.trans hw.symm)
  rintro u w hu ⟨i,hi,hw⟩
  exact hi.separate u w hu hw

end CatLib.WZW.TypeE7
