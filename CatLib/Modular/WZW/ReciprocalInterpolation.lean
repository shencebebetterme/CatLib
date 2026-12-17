/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:49:16 +08:00
-/
module

public import CatLib.Modular.WZW.VectorKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Adding a reciprocal row to polynomial interpolation on positive squares

For r+1 distinct positive real numbers x, the r powers 1, x², …, x²ʳ⁻²
and the reciprocal 1/x interpolate arbitrary values. The proof eliminates
one point at a time. The extra row stays strictly positive because
divided differences in a²−x² preserve positive sums of products of
reciprocal linear factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.VectorKernel
open Finset
open scoped Classical

private inductive Positive : (ℝ → ℝ) → Prop
  | inv (c : ℝ) (hc : 0 ≤ c) : Positive (fun x => (x+c)⁻¹)
  | scale (c : ℝ) (hc : 0 < c) {f} (hf : Positive f) : Positive (fun x => c * f x)
  | add {f g} (hf : Positive f) (hg : Positive g) : Positive (fun x => f x + g x)
  | mul {f g} (hf : Positive f) (hg : Positive g) : Positive (fun x => f x * g x)

private theorem Positive.pos {f : ℝ → ℝ} (hf : Positive f) {a : ℝ} (ha : 0 < a) :
    0 < f a := by
  induction hf <;> dsimp only <;> positivity

private theorem Positive.step {f : ℝ → ℝ} (hf : Positive f) {a : ℝ} (ha : 0 < a) :
    ∃ g, Positive g ∧ ∀ x, 0 < x → f x - f a = (a^2 - x^2) * g x := by
  induction hf with
  | inv c hc =>
    refine ⟨_, .scale (a+c)⁻¹ (by positivity) (.mul (.inv c hc) (.inv a ha.le)), ?_⟩
    intro x hx
    dsimp only
    field_simp
    ring
  | scale c hc hf ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_, .scale c hc hg, fun x hx => ?_⟩
    dsimp only
    rw [← mul_sub, h x hx]
    ring
  | add hf hg ih₁ ih₂ =>
    obtain ⟨f₁,p₁,h₁⟩ := ih₁
    obtain ⟨f₂,p₂,h₂⟩ := ih₂
    refine ⟨_, .add p₁ p₂, fun x hx => ?_⟩
    dsimp only
    linear_combination h₁ x hx + h₂ x hx
  | @mul f g hf hg ih₁ ih₂ =>
    obtain ⟨f₁,p₁,h₁⟩ := ih₁
    obtain ⟨f₂,p₂,h₂⟩ := ih₂
    refine ⟨_, .add (.mul p₁ hg) (.scale (f a) (hf.pos ha) p₂), fun x hx => ?_⟩
    dsimp only
    linear_combination g x * h₁ x hx + f a * h₂ x hx

section
variable {ι : Type} (x : ι → ℝ) (t : ι → ℂ) (ht : Function.Injective t)
  (hx : ∀ i, (x i : ℂ)^2 = t i + 2)
  (e : ι → ℕ → ℂ) (Q : ℕ → ℂ) (unit : ∀ i, e i 0 = 1)
  (recurrence : ∀ i m, e i (m+1) + e i m * t i + (if m = 0 then 0 else e i (m-1)) = Q m)

include hx ht unit recurrence in
private theorem positive_independent (r : ℕ) (R : Finset ι) (hr : R.card ≤ r+1)
    (hp : ∀ i ∈ R, 0 < x i) (f : ι → ℂ)
    (h : ∀ m < r, ∑ j ∈ R, f j * e j m = 0)
    (p : ℝ → ℝ) (hpos : Positive p)
    (hs : ∑ j ∈ R, f j * ↑(p (x j)) = 0) : ∀ j ∈ R, f j = 0 := by
  induction R using Finset.induction_on generalizing r f p with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hr
    have hp₀ := hp i (mem_insert_self _ _)
    have hs₀ (hj : ∀ j ∈ s, f j = 0) : f i = 0 := by
      rw [sum_insert hi, sum_eq_zero (fun j h => by rw [hj j h,zero_mul]), add_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_right (by exact_mod_cast (hpos.pos hp₀).ne')
    by_cases hr₀ : r = 0
    · have he : s = ∅ := card_eq_zero.mp (by omega)
      have hz := hs₀ (by simp [he])
      simp [he,hz]
    have hz : ∑ j ∈ insert i s, f j = 0 := by simpa [unit] using h 0 (by omega)
    let g := fun j => f j * (t j - t i)
    have hg (m : ℕ) (hm : m < r-1) : ∑ j ∈ s, g j * e j m = 0 := by
      have hprev : ∑ j ∈ insert i s, f j * (if m = 0 then 0 else e j (m-1)) = 0 := by
        by_cases he : m = 0
        · simp [he]
        simp only [ite_eq_right he]
        exact h _ (by omega)
      have he (j) : g j * e j m = f j * Q m - f j * e j (m+1) -
          f j * (if m = 0 then 0 else e j (m-1)) - f j * e j m * t i := by
        rw [← recurrence j m]
        unfold g
        ring
      suffices ∑ j ∈ insert i s, g j * e j m = 0 by
        rw [sum_insert hi] at this
        simpa [g] using this
      simp only [he, sum_sub_distrib, ← sum_mul, hz, h (m+1) (by omega), hprev, h m (by omega),
        zero_mul, sub_zero]
    obtain ⟨q,hq,he⟩ := hpos.step hp₀
    have hq₀ : ∑ j ∈ s, g j * ↑(q (x j)) = 0 := by
      suffices ∑ j ∈ insert i s, g j * ↑(q (x j)) = 0 by
        rw [sum_insert hi] at this
        simpa [g] using this
      have hsub (j) (hj : j ∈ insert i s) : g j * ↑(q (x j)) =
          f j * ↑(p (x i)) - f j * ↑(p (x j)) := by
        have hv := congrArg Complex.ofReal (he (x j) (hp _ hj))
        push_cast at hv
        rw [hx, hx] at hv
        unfold g
        linear_combination f j * hv
      rw [sum_congr rfl hsub, sum_sub_distrib, ← sum_mul, hz, hs,zero_mul,sub_zero]
    have hzero (j) (hj : j ∈ s) : f j = 0 := by
      have ne : j ≠ i := by rintro rfl; contradiction
      have hh := ih (r-1) (by omega) (fun j hj => hp _ (mem_insert_of_mem hj)) g hg q hq hq₀ j hj
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (ht.ne ne))
    intro j hj
    rcases mem_insert.mp hj with rfl|hs'
    · exact hs₀ hzero
    exact hzero _ hs'

include hx ht unit recurrence in
theorem reciprocal_independent (r : ℕ) (R : Finset ι) (hr : R.card ≤ r+1)
    (hp : ∀ i ∈ R, 0 < x i) (f : ι → ℂ)
    (h : ∀ m < r, ∑ j ∈ R, f j * e j m = 0)
    (hs : ∑ j ∈ R, f j * (x j : ℂ)⁻¹ = 0) : ∀ j ∈ R, f j = 0 := by
  exact positive_independent x t ht hx e Q unit recurrence r R hr hp f h _
    (.inv 0 le_rfl) (by simpa using hs)

end
end CatLib.WZW.VectorKernel
