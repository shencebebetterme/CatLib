/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:29:44 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicRelations

/-! # Orthogonality of terms whose ratios do not stabilize

Group a finite sum by ratios that are constant along an ultrafilter.
In the limit, mixed terms between different groups disappear. Each
surviving group can be evaluated at the same index in every degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology
open scoped ComplexConjugate Classical
set_option maxHeartbeats 900000

variable {N : ℕ} {ι : Type} {x : ℂ}

namespace Sample
variable (A : Sample N)

theorem value_le (τ : Aut) (hx : x ∈ R N) : ‖τ x‖ ^ 2 ≤ A.size * A.mass x := by
  let j : Fin A.size := ⟨0, A.nonempty⟩
  obtain ⟨π, h⟩ := A.perm (τ.trans (A.g j).symm)
  rw [mass, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr A.nonempty.ne')]
  have e : A.g (π j) x = τ x := (h j x hx).trans ((A.g j).apply_symm_apply (τ x))
  exact le_trans (le_of_eq (congrArg (fun z => ‖z‖ ^ 2) e.symm))
    (single_le_sum (f := fun i => ‖A.g i x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))

theorem gram (s : Finset ι) (c : ι → ℕ) (v : ι → ℂ) (h : ∀ i, v i ^ N = 1) :
    A.mass (∑ i ∈ s, c i * v i) =
      ∑ i ∈ s, ∑ j ∈ s, (c i : ℝ) * c j * (A.avg (v i / v j)).re := by
  have unit (k i) : ‖A.g k (v i)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, h, map_one] : A.g k (v i) ^ N = 1) A.pos.ne'
  have eq (k) : (‖A.g k (∑ i ∈ s, c i * v i)‖ ^ 2 : ℝ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i : ℝ) * c j * (A.g k (v i / v j)).re := by
    have e : ((‖A.g k (∑ i ∈ s, c i * v i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, (c i : ℂ) * c j * A.g k (v i / v j) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp only [map_sum, map_mul, map_natCast, map_div₀, sum_mul, mul_sum,
        ← Complex.inv_eq_conj (unit k _)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    simpa [-Complex.ofReal_pow, Complex.re_sum, Complex.mul_re, Complex.mul_im] using congrArg Complex.re e
  unfold mass
  simp_rw [eq]
  rw [sum_comm]
  simp only [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_div, ← mul_sum, avg, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum,
    mul_div_assoc]

end Sample

variable (U : Ultrafilter ℕ) {D : ℕ → ℕ} (A : ∀ n, Sample (D n))
    (v : ℕ → ι → ℂ) (root : ∀ n i, v n i ^ D n = 1)

def parallelTerms (ne : ∀ n i, v n i ≠ 0) : Setoid ι where
  r i j := ∃ c, ∀ᶠ n in U, v n i / v n j = c
  iseqv := by
    refine ⟨fun i => ⟨1, Eventually.of_forall fun n => div_self (ne n i)⟩, ?_, ?_⟩
    · rintro i j ⟨c, h⟩
      exact ⟨c⁻¹, h.mono fun n hn => by rw [← hn, inv_div]⟩
    rintro i j k ⟨c, h⟩ ⟨b, g⟩
    refine ⟨c * b, ?_⟩
    filter_upwards [h, g] with n hn gn
    rw [← hn, ← gn, div_mul_div_cancel₀ (ne n j)]

include root in
theorem sum_bound (k : ℕ) (τ : Aut)
    (stable : ∀ i j c, (∀ᶠ n in U, v n i / v n j = c) → v k i / v k j = c)
    (s : Finset ι) (c : ι → ℕ) (b : ℝ) (pos : 0 ≤ b)
    (bound : ∀ᶠ n in U, (A n).mass (∑ i ∈ s, c i * v n i) ≤ b ^ 2) :
    ‖τ (∑ i ∈ s, c i * v k i)‖ ≤ s.card * ((A k).size * b) := by
  have ne (n i) : v n i ≠ 0 := fun h => zero_ne_one (α := ℂ)
    (by simpa [h, zero_pow (A n).pos.ne'] using root n i)
  let E := parallelTerms U v ne
  let q : ι → Quotient E := Quotient.mk E
  let S := s.image q
  let F := fun a => s.filter fun i => q i = a
  let z := fun a => ∑ i ∈ F a, c i * v k i
  have mixed (i j : ι) : Tendsto (fun n => (A n).avg (v n i / v n j)) U
      (𝓝 (if q i = q j then (A k).avg (v k i / v k j) else 0)) := by
    have unit (n) : (v n i / v n j) ^ D n = 1 := by rw [div_pow, root, root, div_one]
    split
    · rename_i same
      obtain ⟨a, ha⟩ := (show ∃ a, ∀ᶠ n in U, v n i / v n j = a from Quotient.exact same)
      have eq := stable i j a ha
      apply tendsto_const_nhds.congr'
      filter_upwards [ha] with n hn
      have e := eq.trans hn.symm
      rw [← e]
      exact (A k).agree (A n) (root_mem (unit k)) (root_mem (e.symm ▸ unit n))
    rename_i diff
    exact Sample.vanish A _ (fun n => root_mem (unit n))
      (fun n => isOfFinOrder_iff_pow_eq_one.mpr ⟨_, (A n).pos, unit n⟩) (fun h => diff (Quotient.sound h))
  have maps : ∀ i ∈ s, q i ∈ S := fun _ hi => mem_image_of_mem _ hi
  have limit : Tendsto (fun n => (A n).mass (∑ i ∈ s, c i * v n i)) U
      (𝓝 (∑ a ∈ S, (A k).mass (z a))) := by
    simp only [z, fun n => (A n).gram s c (v n) (root n), fun a => (A k).gram (F a) c (v k) (root k)]
    have rearrange (f : ι → ι → ℝ) :
        (∑ a ∈ S, ∑ i ∈ F a, ∑ j ∈ F a, f i j) =
          ∑ i ∈ s, ∑ j ∈ s, if q i = q j then f i j else 0 := by
      rw [← sum_fiberwise_of_maps_to maps (fun i => ∑ j ∈ s, if q i = q j then f i j else 0)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
      simp only [F, sum_filter, eq_comm (a := a)]
    rw [rearrange]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    simpa [apply_ite Complex.re, mul_ite, Function.comp_def] using
      (tendsto_const_nhds (x := (c i : ℝ) * c j)).mul ((Complex.continuous_re.tendsto _).comp (mixed i j))
  have total := le_of_tendsto limit bound
  have each (a) (ha : a ∈ S) : ‖τ (z a)‖ ≤ (A k).size * b := by
    have mem : z a ∈ R (D k) := sum_mem fun i _ => mul_mem (natCast_mem _ _) (root_mem (root k i))
    have le := (single_le_sum (f := fun j => (A k).mass (z j))
      (fun _ _ => (A k).mass_nonneg _) ha).trans total
    have big : (1 : ℝ) ≤ (A k).size := by exact_mod_cast (A k).nonempty
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact ((A k).value_le τ mem).trans (mul_le_mul (by nlinarith) le ((A k).mass_nonneg _) (sq_nonneg _))
  rw [← sum_fiberwise_of_maps_to maps (fun i => c i * v k i), map_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum each).trans (by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)))

end CatLib.CyclotomicMean
