/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:44:46 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.ResidueBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The finite sieve for three rational codegrees

We use the two projection inequalities (12.3) from S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*, §12.2.
No squareclass or splitting-field hypothesis is used in this test.
The three exceptional spectra will be handled by the norm of the
global dimension.
-/

@[expose] public section
namespace CatLib.RankFive.Quadratic

def smallDiscriminants : List ℕ := [5,8,12,13,17,21,24]

/-- Three complementary rational codegrees after excluding repeated
threes, repeated fours and the inert three-row. -/
structure RationalBounds (f g h c : ℕ) (s : ℝ) : Prop where
  lower : 3 ≤ f
  mid : 4 ≤ g
  last : 5 ≤ h
  fg : f ≤ g
  gh : g ≤ h
  four : f = 4 → 5 ≤ g
  disc : 5 ≤ c
  three : f = 3 → 12 ≤ c
  trace : s = 1 - 1/(f : ℝ) - 1/(g : ℝ) - 1/(h : ℝ)
  proj : (c : ℝ) * s^2 ≤ 1+s
  proj' : s^2 ≤ 1/(c : ℝ) + 4/(Nat.lcm f (Nat.lcm g h) : ℝ)^2

namespace RationalBounds
variable {f g h c : ℕ} {s : ℝ}

private theorem mass_lower (a : RationalBounds f g h c s)
    {i j k : ℕ} (hi : i ≤ f) (hj : j ≤ g) (hk : k ≤ h)
    (pi : 0 < i) (pj : 0 < j) (pk : 0 < k) :
    1 - 1/(i : ℝ) - 1/(j : ℝ) - 1/(k : ℝ) ≤ s := by
  rw [a.trace]
  exact sub_le_sub (sub_le_sub (sub_le_sub_left (one_div_le_one_div_of_le
    (by positivity) (Nat.cast_le.mpr hi)) 1) (one_div_le_one_div_of_le
    (by positivity) (Nat.cast_le.mpr hj))) (one_div_le_one_div_of_le
    (by positivity) (Nat.cast_le.mpr hk))

private theorem violation (a : RationalBounds f g h c s)
    {r : ℝ} (hr : r ≤ s) {m : ℕ} (mc : m ≤ c)
    (p : 1 ≤ 2*(m : ℝ)*r) (bad : 1+r < (m : ℝ)*r^2) : False := by
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr mc) (sq_nonneg s)
  have u := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr p)
  have v := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (s-r))
  linarith only [a.proj,bad,w,u,v]

private theorem violation' (a : RationalBounds f g h c s)
    {r : ℝ} (hr : r ≤ s) (pr : 0 ≤ r) {m : ℕ} (mh : m ≤ h) (pm : 0 < m)
    (bad : 1 / 5 + 4/(m : ℝ)^2 < r^2) : False := by
  have pl := Nat.lcm_pos (lt_of_lt_of_le (by decide) a.lower) (Nat.lcm_pos
    (lt_of_lt_of_le (by decide) a.mid) (lt_of_lt_of_le (by decide) a.last))
  have ml := mh.trans (Nat.le_of_dvd pl (dvd_trans (Nat.dvd_lcm_right g h)
    (Nat.dvd_lcm_right f (Nat.lcm g h))))
  have x : 1 / (c : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast a.disc)
  have y : 4 / (Nat.lcm f (Nat.lcm g h) : ℝ)^2 ≤ 4 / (m : ℝ)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ml) 2)
  exact bad.not_ge ((pow_le_pow_left₀ pr hr 2).trans (a.proj'.trans (add_le_add x y)))

theorem small (a : RationalBounds f g h c s) :
    f ≤ 6 ∧ g ≤ 8 ∧ h ≤ 12 ∧ c ≤ 25 := by
  have ⟨hf,hg,hh,fg,gh,four,hc,_,_,_,_⟩ := a
  have fc : f ≤ 6 := by
    by_contra! b
    apply a.violation (a.mass_lower b (by omega : 7 ≤ g) (by omega : 7 ≤ h)
      (by omega) (by omega) (by omega)) hc <;> norm_num
  have cc : c ≤ 25 := by
    by_contra! b
    apply a.violation (a.mass_lower hf hg hh (by omega) (by omega) (by omega)) b <;> norm_num
  refine ⟨fc,?_,?_,cc⟩
  · by_contra! b
    by_cases e : f = 3
    · apply a.violation (a.mass_lower hf b (by omega : 9 ≤ h)
        (by omega) (by omega) (by omega)) (a.three e) <;> norm_num
    · apply a.violation' (a.mass_lower (by omega : 4 ≤ f) b (by omega : 9 ≤ h)
        (by omega) (by omega) (by omega)) _ (by omega : 9 ≤ h) <;> norm_num
  · by_contra! b
    by_cases e : f = 3
    · apply a.violation (a.mass_lower hf hg b (by omega) (by omega) (by omega))
        (a.three e) <;> norm_num
    · apply a.violation' (a.mass_lower (by omega : 4 ≤ f) (by omega : 5 ≤ g) b
        (by omega) (by omega) (by omega)) _ b <;> norm_num


private def admissible (f g h c : ℕ) : Prop :=
  let p : ℤ := (f:ℤ)*g*h
  let q := p - (g:ℤ)*h - (f:ℤ)*h - (f:ℤ)*g
  let L : ℤ := Nat.lcm f (Nat.lcm g h)
  f ≤ g ∧ g ≤ h ∧ (f = 4 → 5 ≤ g) ∧ (f = 3 → 12 ≤ c) ∧
    (c:ℤ)*q^2 ≤ p^2+q*p ∧ L^2*((c:ℤ)*q^2-p^2) ≤ 4*c*p^2

private instance (f g h c : ℕ) : Decidable (admissible f g h c) := by
  unfold admissible
  infer_instance

private theorem scaled (a : RationalBounds f g h c s) : admissible f g h c := by
  have hf : 0 < (f : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) a.lower)
  have hg : 0 < (g : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) a.mid)
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) a.last)
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) a.disc)
  let p : ℤ := (f:ℤ)*g*h
  let q := p - (g:ℤ)*h - (f:ℤ)*h - (f:ℤ)*g
  let L : ℤ := Nat.lcm f (Nat.lcm g h)
  have hl : 0 < (L : ℝ) := by
    have := Nat.lcm_pos (lt_of_lt_of_le (by decide) a.lower) (Nat.lcm_pos
      (lt_of_lt_of_le (by decide) a.mid) (lt_of_lt_of_le (by decide) a.last))
    unfold L
    positivity
  have eq : (q : ℝ) = s*p := by
    unfold q p
    push_cast
    rw [a.trace]
    field_simp
  refine ⟨a.fg,a.gh,a.four,a.three,?_,?_⟩
  · change (c:ℤ)*q^2 ≤ p^2+q*p
    suffices (c:ℝ)*(q:ℝ)^2 ≤ (p:ℝ)^2+q*p by exact_mod_cast this
    rw [eq]
    linear_combination (p:ℝ)^2 * a.proj
  · change L^2*((c:ℤ)*q^2-p^2) ≤ 4*c*p^2
    suffices (L:ℝ)^2*((c:ℝ)*(q:ℝ)^2-(p:ℝ)^2) ≤ 4*c*(p:ℝ)^2 by exact_mod_cast this
    have e : s^2 ≤ 1/(c:ℝ)+4/(L:ℝ)^2 := by simpa only [L,Int.cast_natCast] using a.proj'
    field_simp at e
    rw [eq]
    linear_combination (p:ℝ)^2 * e

end RationalBounds

/-- Surviving cases. The unequal codegree is placed first in `pairCases`. -/
def Shortlist (f g h c : ℕ) : Prop :=
  (f < g ∧ g < h ∧ (⟨f,g,h,c⟩ : Spectrum) ∈ distinctCases) ∨
  (f < g ∧ g = h ∧ (⟨f,g,h,c⟩ : Spectrum) ∈ pairCases) ∨
  (f = g ∧ g < h ∧ (⟨h,f,g,c⟩ : Spectrum) ∈ pairCases) ∨
  (f = g ∧ g = h ∧ (⟨f,g,h,c⟩ : Spectrum) ∈ tripleCases) ∨
  (f = 4 ∧ g = 5 ∧ h = 5 ∧ c = 5) ∨
  (f = 4 ∧ g = 8 ∧ h = 8 ∧ c = 5) ∨
  (f = 5 ∧ g = 5 ∧ h = 5 ∧ c = 8)

private instance (f g h c : ℕ) : Decidable (Shortlist f g h c) := by
  unfold Shortlist
  infer_instance

set_option maxHeartbeats 5000000 in
private theorem sieve :
    [3,4,5,6].all (fun f => [4,5,6,7,8].all (fun g =>
      [5,6,7,8,9,10,11,12].all (fun h => smallDiscriminants.all fun c =>
        decide (RationalBounds.admissible f g h c → Shortlist f g h c)))) = true := by
  decide +kernel

theorem RationalBounds.shortlist {f g h c : ℕ} {s : ℝ} (a : RationalBounds f g h c s)
    (disc : c ≤ 25 → c ∈ smallDiscriminants) : Shortlist f g h c := by
  obtain ⟨hf,hg,hh,hc⟩ := a.small
  have ff := a.lower
  have gg := a.mid
  have tt := a.last
  have eq := List.all_eq_true.mp sieve f (by simp; omega)
  replace eq := List.all_eq_true.mp eq g (by simp; omega)
  replace eq := List.all_eq_true.mp eq h (by simp; omega)
  exact (of_decide_eq_true (List.all_eq_true.mp eq c (disc hc))) a.scaled

end CatLib.RankFive.Quadratic
