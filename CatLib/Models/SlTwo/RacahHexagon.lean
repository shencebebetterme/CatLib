/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:57:42 +08:00
-/
module

public import CatLib.Models.SlTwo.FundamentalMatrix
public import CatLib.Models.SlTwo.RacahReverse
public import CatLib.Models.SlTwo.RacahFundamentalOrthogonality

/-! # The fundamental quantum Racah hexagon

The hexagon for crossing `V_a` past `V_b ⊗ V₁` has at most two terms.
Reversing the external labels puts each matrix in fundamental form, and
the closed two-channel identity applies, including at the alcove walls.
No pentagon or global orthogonality hypothesis is needed here.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Racah
variable {k : ℕ}

private theorem crossing_sum_one (hk : 1 ≤ k) (a b d i j : Weight k)
    (hdi : (channels k).allows d ⟨1, by omega⟩ i) (haib : (channels k).allows a i b)
    (haj : (channels k).allows a ⟨1, by omega⟩ j) (hdjb : (channels k).allows d j b)
    {p s t r : ℕ} (fr : FundamentalFrame k a b d p s t r) :
    let u : Weight k := ⟨1, by omega⟩
    ∑ l, racahF k a b u d i l * crossing k a l d * racahF k b u a d l j =
      (-qPhase k (b.val+1) * (fundamentalLower k a d b i * fundamentalLower k d a b j) +
        fundamentalUpper k a d b i * fundamentalUpper k d a b j) * upperPhase k a b d r := by
  intro u
  let C := upperPhase k a b d r
  let L := fundamentalLower k a d b i * -(qPhase k (b.val+1) * C) * fundamentalLower k d a b j
  let U := fundamentalUpper k a d b i * C * fundamentalUpper k d a b j
  have hl (h : L ≠ 0) : 0 < b.val := by
    obtain ⟨l, e, _⟩ := fundamentalLower_exists hk d a b j haj hdjb (right_ne_zero_of_mul h)
    omega
  have hu (h : U ≠ 0) : b.val < k := by
    obtain ⟨l, e, _⟩ := fundamentalUpper_exists hk d a b j haj hdjb (right_ne_zero_of_mul h)
    omega
  refine Eq.trans (b := L + U) ?_ (by unfold L U C; ring)
  rw [← sum_neighbors b L U hl hu]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [racahF_swap_output k a b u d i l, racahF_reverse k b u a d l j,
    racahF_one_eq_neighbors hk a d b i hdi haib, racahF_one_eq_neighbors hk d a b j haj hdjb]
  by_cases hlow : l.val+1 = b.val
  · simp only [ite_eq_left hlow, ite_eq_right (show b.val+1 ≠ l.val by omega),
      ite_eq_right (show l.val ≠ b.val+1 by omega), add_zero]
    by_cases hn : fundamentalLower k d a b j = 0
    · simp [L, hn]
    obtain ⟨z, hz, hz'⟩ := fundamentalLower_exists hk d a b j haj hdjb hn
    have he : z = l := Fin.ext (by omega)
    subst z
    rw [channels_reflect k d a l, channels_symmetric k l a] at hz'
    rw [crossing_lower fr hz' hlow]
  by_cases hhigh : l.val = b.val+1
  · simp only [ite_eq_right hlow, ite_eq_left hhigh, ite_eq_left hhigh.symm, zero_add]
    by_cases hn : fundamentalUpper k d a b j = 0
    · simp [U, hn]
    obtain ⟨z, hz, hz'⟩ := fundamentalUpper_exists hk d a b j haj hdjb hn
    have he : z = l := Fin.ext (by omega)
    subst z
    rw [channels_reflect k d a l, channels_symmetric k l a] at hz'
    rw [crossing_upper fr hz' hhigh]
  simp [hlow, hhigh, Ne.symm hhigh]

/-- The generator hexagon for the explicit `q`-factorial Racah coefficient
and the Casimir exchange, at every positive level. -/
theorem racahF_hexagon_one (hk : 1 ≤ k) (a b d i j : Weight k) :
    let u : Weight k := ⟨1, by omega⟩
    ∑ l, racahF k a b u d i l * crossing k a l d * racahF k b u a d l j =
      crossing k a b i * racahF k b a u d i j * crossing k a u j := by
  intro u
  by_cases h : ((channels k).allows a b i ∧ (channels k).allows i u d) ∧
      ((channels k).allows a u j ∧ (channels k).allows b j d)
  · obtain ⟨⟨hab, hi⟩, haj, hbj⟩ := h
    obtain ⟨p, s, t, r, fr⟩ := exists_frame hk hab hi
    have hdi : (channels k).allows d u i := (channels_reflect k d u i).trans hi
    have haib : (channels k).allows a i b := by
      rw [channels_symmetric k a i, channels_reflect k i a, channels_symmetric k b a]
      exact hab
    have hdjb : (channels k).allows d j b := (channels_reflect k d j b).trans hbj
    have h₁ : i.val+1 = d.val ∨ i.val = d.val+1 := by
      have := (allows_one_iff hk i d).mp hi
      omega
    have h₂ : j.val+1 = a.val ∨ j.val = a.val+1 := by
      have := (allows_one_iff hk a j).mp haj
      omega
    rw [crossing_sum_one hk a b d i j hdi haib haj hdjb fr,
      fr.matrix (by omega) (by omega) (by omega),
      racahF_one hk b a d i j ((channels_symmetric k b a i).trans hab) hi haj hbj,
      mul_right_comm (crossing k a b i), crossing_product fr (show u.val = 1 from rfl) h₁ h₂ hab haj]
    ring
  · have hz : racahF k b a u d i j = 0 := by
      by_contra hn
      have hs := racahF_supported _ _ _ _ _ _ _ hn
      simp only [Bool.and_eq_true] at hs
      exact h ⟨⟨(channels_symmetric k a b i).trans hs.1.1.1, hs.1.1.2⟩, hs.1.2, hs.2⟩
    rw [hz, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro l _
    by_contra hn
    have hx := racahF_supported _ _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have hy := racahF_supported _ _ _ _ _ _ _ (right_ne_zero_of_mul hn)
    simp only [Bool.and_eq_true] at hx hy
    exact h ⟨hx.1.1, (channels_symmetric k a u j).trans hy.1.2, hy.2⟩

end CatLib.SlTwo
