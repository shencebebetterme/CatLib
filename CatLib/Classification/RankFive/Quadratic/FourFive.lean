/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:51:12 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.PairBounds
import Mathlib.Algebra.BigOperators.ModEq

/-!
# A four-row and two five-rows

For the last case of §12.2 of S. Palcoux, *Grothendieck rings of
complex fusion categories: rank 5*, the indicator bound makes the
norm of D/20 at most 28. Its quadratic equation then forces norm one.
The discriminant coefficients of the four nonunit dimensions must
all be even. Since D/20 = D/4 − D/5 is an integral linear combination
of dimensions, its odd coefficient is impossible. This argument
needs no description of the five-rows or their fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open QuadraticCharacter

private theorem small_norm (P : ConjugatePair 5) (ord : P.lo < P.hi)
    (mass : P.mass = 7/20) {m : ℕ} (norm : P.norm = 400*m)
    {y : ℝ} (bound : y^2*P.hi ≤ 5)
    (joint : 4*P.gap + 1/10 - 2*y ≤ 3/Real.sqrt 5) : m ≤ 28 := by
  have np := P.norm_pos
  have n : (400:ℝ) ≤ P.norm := by exact_mod_cast (show 400 ≤ P.norm by omega)
  have gap : 3/Real.sqrt 5 ≤ 4*P.gap := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) P.gap_nonneg)
    have u := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num) n
    have t := P.mass_sq
    rw [mass] at t
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    linarith only [t,u]
  have y0 : 1/20 ≤ y := by linarith only [gap,joint]
  have cap : P.hi ≤ 2000 := by
    have y2 := pow_le_pow_left₀ (by norm_num) y0 2
    linarith only [bound,mul_le_mul_of_nonneg_right y2 P.hi_pos.le]
  have t := P.mass_norm
  rw [mass,norm,P.sum] at t
  push_cast at t
  have : (m:ℝ) < 29 := by linarith only [t,ord,cap]
  have : m < 29 := by exact_mod_cast this
  omega

private theorem check_small :
    (List.range 29).all (fun m => (List.range 90).all fun k =>
      decide (0 < m → 49*m^2 = 4*m + 5*k^2 → m = 1 ∧ k = 3)) = true := by
  decide +kernel

private theorem norm_one {m : ℕ} {k : ℤ} (hm : 0 < m) (small : m ≤ 28)
    (eq : 49*(m:ℤ)^2 = 4*m + 5*k^2) (pos : 0 ≤ k) : m = 1 ∧ k = 3 := by
  have w : 49*m^2 = 4*m + 5*k.toNat^2 := by
    exact_mod_cast (show 49*(m:ℤ)^2 = 4*m + 5*(k.toNat:ℤ)^2 by
      rwa [Int.toNat_of_nonneg pos])
  have bk : k.toNat < 90 := by
    by_contra! large
    nlinarith only [w,Nat.pow_le_pow_left small 2,Nat.pow_le_pow_left large 2]
  have a := List.all_eq_true.mp check_small m (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a k.toNat (List.mem_range.mpr bk)) hm w
  omega

variable {ι : Type*} [Fintype ι]

private theorem even_coordinates (sz : Fintype.card ι = 4) (b z : ι → ℤ)
    (len : ∑ i, b i ^2 = 28) (tri : ∑ i, z i ^2 = 3)
    (orth : ∑ i, z i * b i = 0) : ∀ i, 2 ∣ b i := by
  have par : (∑ i, b i ^2) ≡ ∑ i, b i % 2 [ZMOD 4] := by
    apply Int.ModEq.sum
    intro i _
    change _ % 4 = _ % 4
    rw [Int.sq_emod_four]
    omega
  have low (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ b i % 2 := by omega
  have top (i : ι) (_ : i ∈ Finset.univ) : b i % 2 ≤ 1 := by omega
  have upper := Finset.sum_le_sum top
  simp [sz] at upper
  have lower := Finset.sum_nonneg low
  change _ % 4 = _ % 4 at par
  have cases : ∑ i, b i % 2 = 0 ∨ ∑ i, b i % 2 = 4 := by omega
  rcases cases with zero|four
  · intro i
    have := Finset.single_le_sum low (Finset.mem_univ i)
    omega
  · have all (i : ι) : b i % 2 = 1 := by
      by_contra h
      have t := Finset.sum_lt_sum top ⟨i,Finset.mem_univ i,lt_of_le_of_ne (top i (Finset.mem_univ i)) h⟩
      simp [sz,four] at t
    have q : (∑ i, z i*b i) ≡ ∑ i, z i^2 [ZMOD 2] := by
      apply Int.ModEq.sum
      intro i _
      change _ % 2 = _ % 2
      rw [Int.mul_emod,all,pow_two,Int.mul_emod (z i) (z i)]
      rcases (show z i % 2 = 0 ∨ z i % 2 = 1 by omega) with h|h <;> norm_num [h]
    rw [orth,tri] at q
    exact False.elim ((by decide : ¬ ((0:ℤ) ≡ 3 [ZMOD 2])) q)


theorem no_four_five {c : ℕ} (P : ConjugatePair c) (disc : c = 5) (ord : P.lo < P.hi)
    (mass : P.mass = 7/20) (div : 400 ∣ P.norm)
    {y : ℝ} (bound : y^2*P.hi ≤ 5)
    (joint : 4*P.gap + 1/10 - 2*y ≤ 3/Real.sqrt 5)
    (sz : Fintype.card ι = 4) (b z : ι → ℤ)
    (len : (P.trace:ℤ) = 5*∑ i, b i ^2) (tri : ∑ i, z i ^2 = 3)
    (orth : ∑ i, z i * b i = 0)
    (span : ∃ k : ι → ℤ, (P.coeff:ℤ) = 20 * ∑ i, k i*b i) : False := by
  subst c
  obtain ⟨m,norm⟩ := div
  obtain ⟨k,lift⟩ := span
  have size := small_norm P ord mass norm bound joint
  have pos : 0 < m := by have := P.norm_pos; omega
  have t := P.mass_norm
  rw [mass,norm] at t
  push_cast at t
  have tr : P.trace = 140*m := by
    exact_mod_cast (show (P.trace:ℝ) = 140*m by linarith only [t])
  have d : (P.trace:ℤ)^2 = 4*P.norm + 5*(P.coeff:ℤ)^2 := by exact_mod_cast P.discriminant
  rw [tr,norm,lift] at d
  push_cast at d
  obtain ⟨rfl,odd⟩ := norm_one (k := ∑ i, k i*b i) pos size
    (by linarith only [d]) (by omega)
  rw [tr] at len
  have even := even_coordinates sz b z (by omega) tri orth
  have : (2:ℤ) ∣ ∑ i, k i*b i := Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (even i) _
  omega

end CatLib.RankFive.Quadratic
