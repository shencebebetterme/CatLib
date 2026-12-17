/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:58:15 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Symmetric series expansion of the quantum Racah coefficient

Reflecting `[z+1]!` about level `k` supplies the eighth denominator in
the symmetric kernel. The four face factors contribute exactly the sixteen
quantum factorials in `volume`, divided by `[k+1]!^4`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- Complementary quantum factorials satisfy `[n]! [k+1−n]! = [k+1]!`. -/
theorem qFactorial_complement (k n : ℕ) (hn : n ≤ k+1) :
    qFactorial k n * qFactorial k (k+1-n) = qFactorial k (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have reflect : qNumber k (k-n+1) = qNumber k (n+1) := by
      rw [← Racah.bracket_nat, ← Racah.bracket_nat,
        show ((k-n+1 : ℕ) : ℤ) = (k : ℤ)+2-((n+1 : ℕ) : ℤ) by omega, Racah.bracket_reflect]
    have step (j : ℕ) : qFactorial k (j+1) = qFactorial k j * qNumber k (j+1) := by
      rw [qFactorial, Finset.prod_range_succ, qFactorial]
    have h := ih (by omega)
    rw [show k+1-n = k-n+1 by omega, step (k-n), reflect] at h
    rw [step n, show k+1-(n+1) = k-n by omega, mul_right_comm, mul_assoc]
    exact h

namespace Racah

private theorem invFact_sub (k a b : ℕ) (h : b ≤ a) :
    invFact k ((a : ℤ)-b) = (qFactorial k (a-b))⁻¹ := by
  rw [invFact, ite_eq_left (by omega), show ((a : ℤ)-b).toNat = a-b by omega]

/-- The usual alternating sum is `[k+1]!` times the symmetric finite-support
series, with `k` as the additional upper bound. -/
theorem alternating_eq_series (k A B C D E G H : ℕ) :
    alternating k A B C D E G H =
      qFactorial k (k+1) * series k A B C D k E G H := by
  let s := Finset.Icc (max (max A B) (max C D)) (min k (min E (min G H)))
  have eq : series k A B C D k E G H =
      ∑ v ∈ s.image (fun z : ℕ => (z : ℤ)), kernel k A B C D k E G H v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    have := kernel_support (show kernel k A B C D k E G H v ≠ 0 from hv)
    exact Finset.mem_image.mpr ⟨v.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
  rw [eq, Finset.sum_image (by exact fun _ _ _ _ h => Int.ofNat_inj.mp h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hz
  have comp := qFactorial_complement k (z+1) (by omega)
  rw [show k+1-(z+1) = k-z by omega] at comp
  have hc : qFactorial k (z+1) = qFactorial k (k+1) * (qFactorial k (k-z))⁻¹ := by
    rw [← comp, mul_inv_cancel_right₀ (qFactorial_pos k (k-z) (by omega)).ne']
  rw [kernel, zpow_natCast, invFact_sub k z A (by omega), invFact_sub k z B (by omega),
    invFact_sub k z C (by omega), invFact_sub k z D (by omega), invFact_sub k k z (by omega),
    invFact_sub k E z (by omega), invFact_sub k G z (by omega), invFact_sub k H z (by omega),
    hc, div_eq_mul_inv]
  simp only [mul_inv_rev]
  ac_rfl

private theorem delta_factor (k a b c p : ℕ) (hp : (a+b+c)/2 = p) (hk : p ≤ k) :
    deltaSq k a b c = fac k ((k : ℤ)-p) * fac k ((p : ℤ)-a) * fac k ((p : ℤ)-b) *
      fac k ((p : ℤ)-c) / qFactorial k (k+1) := by
  have h := qFactorial_complement k (p+1) (by omega)
  rw [show k+1-(p+1) = k-p by omega] at h
  have hf := qFactorial_pos k (p+1) (by omega)
  have hg := qFactorial_pos k (k-p) (by omega)
  have sub (i j : ℕ) : fac k ((i : ℤ)-j) = qFactorial k (i-j) := by
    rw [fac, show ((i : ℤ)-j).toNat = i-j by omega]
  simp only [deltaSq, hp, sub, ← h]
  field_simp

set_option maxHeartbeats 800000 in
/-- The twelve face differences are the differences between the three
quadrilateral bounds and the four face bounds. Reflection supplies the
remaining four differences from the level. -/
theorem delta_product (k a b c d x y A B C D E G H : ℕ)
    (ha : a+b+x = A+A) (hb : x+c+d = B+B) (hc : b+c+y = C+C) (hd : a+y+d = D+D)
    (he : a+b+c+d = E+E) (hg : a+x+c+y = G+G) (hh : b+x+d+y = H+H)
    (hA : A ≤ k) (hB : B ≤ k) (hC : C ≤ k) (hD : D ≤ k) :
    deltaSq k a b x * deltaSq k x c d * deltaSq k b c y * deltaSq k a y d =
      volume k A B C D k E G H / qFactorial k (k+1)^4 := by
  rw [delta_factor k a b x A (by omega) hA, delta_factor k x c d B (by omega) hB,
    delta_factor k b c y C (by omega) hC, delta_factor k a y d D (by omega) hD]
  unfold volume block
  rw [show (E : ℤ)-A = (B : ℤ)-x by omega, show (G : ℤ)-A = (C : ℤ)-b by omega,
    show (H : ℤ)-A = (D : ℤ)-a by omega, show (E : ℤ)-B = (A : ℤ)-x by omega,
    show (G : ℤ)-B = (D : ℤ)-d by omega, show (H : ℤ)-B = (C : ℤ)-c by omega,
    show (E : ℤ)-C = (D : ℤ)-y by omega, show (G : ℤ)-C = (A : ℤ)-b by omega,
    show (H : ℤ)-C = (B : ℤ)-c by omega, show (E : ℤ)-D = (C : ℤ)-y by omega,
    show (G : ℤ)-D = (B : ℤ)-d by omega, show (H : ℤ)-D = (A : ℤ)-a by omega]
  simp only [div_eq_mul_inv, mul_inv_rev, show ∀ u : ℝ, u^4 = u*u*u*u by intro u; ring]
  ac_rfl

private theorem sqrt_cancel {w : ℝ} (hw : 0 < w) (r x s : ℝ) :
    r * Real.sqrt (x / w^4) * (w * s) = r * Real.sqrt x / w * s := by
  rw [Real.sqrt_div' _ (by positivity), show w^4 = (w^2)^2 by ring, Real.sqrt_sq (sq_nonneg w)]
  field_simp

set_option maxHeartbeats 800000 in
/-- The real coefficient in the symmetric form with natural half-perimeters. -/
theorem entry_eq_series (k : ℕ) (a b c d x y : Weight k)
    (hab : (channels k).allows a b x) (hxc : (channels k).allows x c d)
    (hbc : (channels k).allows b c y) (hay : (channels k).allows a y d) :
    let A := (a.val+b.val+x.val)/2
    let B := (x.val+c.val+d.val)/2
    let C := (b.val+c.val+y.val)/2
    let D := (a.val+y.val+d.val)/2
    let E := (a.val+b.val+c.val+d.val)/2
    let G := (a.val+x.val+c.val+y.val)/2
    let H := (b.val+x.val+d.val+y.val)/2
    entry k a b c d x y = (-1 : ℝ)^E *
      Real.sqrt (qdim k x * qdim k y * volume k A B C D k E G H) /
        qFactorial k (k+1) * series k A B C D k E G H := by
  intro A B C D E G H
  rw [allows_iff, fusion_eq_one_iff] at hab hxc hbc hay
  obtain ⟨_, ⟨_, _⟩, _⟩ := hab
  obtain ⟨_, ⟨_, _⟩, _⟩ := hxc
  obtain ⟨_, ⟨_, _⟩, _⟩ := hbc
  obtain ⟨_, ⟨_, _⟩, _⟩ := hay
  have δ := delta_product k a b c d x y A B C D E G H (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold entry
  rw [qNumber_succ, qNumber_succ, alternating_eq_series,
    mul_assoc (qdim k x * qdim k y) _ (deltaSq k x c d),
    mul_assoc (qdim k x * qdim k y) _ (deltaSq k b c y),
    mul_assoc (qdim k x * qdim k y) _ (deltaSq k a y d), δ, ← mul_div_assoc]
  exact sqrt_cancel (qFactorial_pos k (k+1) le_rfl) _ _ _

end Racah

open Racah

/-- The Racah coefficient as a balanced series on integer indices. Its eight
bounds are four face half-perimeters, the level, and three quadrilateral
half-perimeters. -/
theorem racahF_eq_series (k : ℕ) (a b c d x y : Weight k)
    (hab : (channels k).allows a b x) (hxc : (channels k).allows x c d)
    (hbc : (channels k).allows b c y) (hay : (channels k).allows a y d) :
    let A := ((a.val : ℤ)+b.val+x.val)/2
    let B := ((x.val : ℤ)+c.val+d.val)/2
    let C := ((b.val : ℤ)+c.val+y.val)/2
    let D := ((a.val : ℤ)+y.val+d.val)/2
    let E := ((a.val : ℤ)+b.val+c.val+d.val)/2
    let G := ((a.val : ℤ)+x.val+c.val+y.val)/2
    let H := ((b.val : ℤ)+x.val+d.val+y.val)/2
    racahF k a b c d x y = (((-1 : ℝ)^E *
      Real.sqrt (qdim k x * qdim k y * volume k A B C D k E G H) /
        qFactorial k (k+1) * series k A B C D k E G H : ℝ) : ℂ) := by
  rw [racahF, ite_eq_left (by simp [hab, hxc, hbc, hay]), entry_eq_series k a b c d x y hab hxc hbc hay]
  dsimp only
  have cast (i j l : ℕ) : (((i+j+l)/2 : ℕ) : ℤ) = ((i : ℤ)+j+l)/2 := by omega
  have cast' (i j l n : ℕ) : (((i+j+l+n)/2 : ℕ) : ℤ) = ((i : ℤ)+j+l+n)/2 := by omega
  simp only [← cast, ← cast', zpow_natCast]
end CatLib.SlTwo
