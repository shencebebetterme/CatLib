/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Codegrees.CodegreeGalois
public import CatLib.Classification.RankTwo.Obstructions
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Purity of the rank-three near-group channel

Suppose the ordinary and signed noninvertible dimensions satisfy the two
near-group quadratics. If the ratio of the two global dimensions is integral,
the signed coefficient cannot have smaller absolute value than the original
coefficient at multiplicity two or above.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open Polynomial

private theorem nearIntegral {A : Type*} [CommRing A] {a : ℤ} {x : A}
    (h : x^2 = 2 + (a : A)*x) : IsIntegral ℤ x := by
  let P : ℤ[X] := X^2 - (2 + C a * X)
  have mon : P.Monic := by
    apply monic_X_pow_sub
    compute_degree
    norm_num
  refine ⟨P, mon, ?_⟩
  change aeval x P = 0
  simpa [P, map_ofNat] using sub_eq_zero.mpr h

/-- The rational roots of an integral near-group quadratic are signed
divisors of two. -/
private theorem rational_near_root {a : ℤ} {x : ℂ} (h : x^2 = 2 + (a : ℂ)*x)
    (rat : ∃ q : ℚ, (q : ℂ) = x) : x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 := by
  obtain ⟨q, rfl⟩ := rat
  have hq : q ^ 2 = 2 + (a : ℚ)*q := by exact_mod_cast h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ q from nearIntegral hq)
  change (z : ℚ) = q at hz
  subst q
  have hz' : z*(z-a) = 2 := by
    have eq : z^2 = 2+a*z := by exact_mod_cast hq
    linarith only [eq, show z*(z-a) = z^2-a*z by ring]
  have dvd : z ∣ 2 := ⟨z-a, hz'.symm⟩
  have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 2) dvd
  have lower := Int.le_of_dvd (by decide : (0 : ℤ) < 2) (neg_dvd.mpr dvd)
  have nz : z ≠ 0 := by intro zero; simp [zero] at hz'
  have cases : z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2 := by omega
  rcases cases with h | h | h | h <;> norm_num [h]

private theorem near_moved {a : ℤ} {x : ℂ} (h : x^2 = 2 + (a : ℂ)*x)
    (σ : ℂ ≃+* ℂ) (hm : σ x ≠ x) : σ x = a-x := by
  have h' : (σ x)^2 = 2 + (a : ℂ)*σ x := by simpa only [map_pow, map_add, map_ofNat, map_mul, map_intCast] using congrArg σ h
  have : (σ x-x)*(σ x+x-a) = 0 := by linear_combination h' - h
  linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hm)

private theorem near_move {a : ℤ} {x : ℂ} (h : x^2 = 2 + (a : ℂ)*x)
    (irr : ¬ ∃ q : ℚ, (q : ℂ) = x) : ∃ σ : ℂ ≃+* ℂ, σ x ≠ x :=
  exists_complex_aut_moving (mem_algebraicClosure_iff'.mpr ((nearIntegral h).tower_top (A := ℚ))) irr

private theorem simultaneous_move {u x : ℂ} (h : ∃ σ : ℂ ≃+* ℂ, σ u ≠ u) (h' : ∃ τ : ℂ ≃+* ℂ, τ x ≠ x) :
    ∃ σ : ℂ ≃+* ℂ, σ u ≠ u ∧ σ x ≠ x := by
  obtain ⟨σ, hu⟩ := h
  obtain ⟨τ, hx⟩ := h'
  by_cases sx : σ x = x
  · by_cases tu : τ u = u
    · exact ⟨σ.trans τ, fun eq => hu (τ.injective (show τ (σ u) = τ u from eq.trans tu.symm)),
        by simpa only [RingEquiv.trans_apply, sx] using hx⟩
    · exact ⟨τ, tu, hx⟩
  · exact ⟨σ, hu, sx⟩

private theorem near_norm {a : ℤ} {x : ℂ} (h : x^2 = 2 + (a : ℂ)*x) (σ : ℂ ≃+* ℂ) (hm : σ x ≠ x) :
    (2+x^2)*σ (2+x^2) = 2*((a : ℂ)^2+8) := by
  simp only [map_add, map_ofNat, map_pow, near_moved h σ hm]
  linear_combination (x^2 - a*x + 6) * h

private theorem integral_norm_quotient {a b : ℂ} (hi : IsIntegral ℤ (a / b)) (σ : ℂ ≃+* ℂ) :
    IsIntegral ℤ ((a * σ a) / (b * σ b)) := by
  have hi' := hi.map (σ.toRingHom.toIntAlgHom)
  change IsIntegral ℤ (σ (a/b)) at hi'
  simpa only [map_div₀, div_mul_div_comm] using hi.mul hi'

private theorem norm_lower (q : ℚ) (h : IsIntegral ℤ (q : ℂ)) (pos : 0 < q) : 1 ≤ q := by
  have hq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (z : ℚ) = q at hz
  rw [← hz] at pos ⊢
  have zp : 0 < z := by exact_mod_cast pos
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

/-- If the large near-group rule has an integral dimension quotient, all
copies of the noninvertible simple have the same sphericalization sign. -/
theorem near_group_signed_purity {m : ℕ} {a : ℤ} {x u : ℂ} (hm : 2 ≤ m)
    (habs : a.natAbs ≤ m) (hx : x^2 = 2 + (a : ℂ)*x) (hu : u^2 = 2 + (m : ℂ)*u)
    (hi : IsIntegral ℤ ((2+x^2)/(2+u^2))) : a.natAbs = m := by
  have hu' : u^2 = 2 + ((m : ℤ) : ℂ)*u := by exact_mod_cast hu
  have irr : ¬ ∃ q : ℚ, (q : ℂ) = u := by
    intro rat
    rcases rational_near_root hu' rat with e | e | e | e <;> rw [e] at hu <;>
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    all_goals
      have eq := congrArg Complex.re hu
      norm_num [Complex.mul_re] at eq
      linarith
  by_cases xr : ∃ q : ℚ, (q : ℂ) = x
  · obtain ⟨σ, moved⟩ := near_move hu' irr
    have num : (2+x^2)*σ (2+x^2) = 9 ∨ (2+x^2)*σ (2+x^2) = 36 := by
      rcases rational_near_root hx xr with e | e | e | e <;> norm_num [e, map_ofNat]
    have norm := integral_norm_quotient hi σ
    rw [near_norm hu' σ moved] at norm
    have impossible (v : ℤ) (hv : v = 9 ∨ v = 36)
        (hh : IsIntegral ℤ ((v : ℂ)/(2*((m : ℂ)^2+8)))) : False := by
      let q : ℚ := v/(2*((m : ℚ)^2+8))
      have qi : IsIntegral ℤ (q : ℂ) := by simpa [q] using hh
      have qi' : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp qi
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp qi'
      change (z : ℚ) = q at hz
      have denom : (2*((m : ℚ)^2+8)) ≠ 0 := by positivity
      have eq : z*(2*((m : ℤ)^2+8)) = v := by exact_mod_cast (eq_div_iff denom).mp hz
      have mp : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have large : 24 ≤ 2*((m : ℤ)^2+8) := by nlinarith only [mp, mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) mp]
      have zp : 0 < z := by
        by_contra! zz
        have bound := mul_nonpos_of_nonpos_of_nonneg zz (show 0 ≤ 2*((m:ℤ)^2+8) by omega)
        omega
      have zu : z < 2 := by
        by_contra! zz
        have bound := mul_le_mul_of_nonneg_right zz (show 0 ≤ 2*((m:ℤ)^2+8) by omega)
        omega
      have z1 : z = 1 := by omega
      rw [z1, one_mul] at eq
      rcases hv with rfl | rfl
      · omega
      · have msq : (m : ℤ)^2 = 10 := by linarith only [eq]
        by_cases h3 : m ≤ 3
        · interval_cases m <;> norm_num at msq
        · have m4 : (4 : ℤ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
          nlinarith only [msq, mul_self_le_mul_self (by decide : (0:ℤ) ≤ 4) m4]
    rcases num with n | n
    · rw [n] at norm; exact False.elim (impossible 9 (Or.inl rfl) (by simpa using norm))
    · rw [n] at norm; exact False.elim (impossible 36 (Or.inr rfl) (by simpa using norm))
  · obtain ⟨σ, um, xm⟩ := simultaneous_move (near_move hu' irr) (near_move hx xr)
    have norm := integral_norm_quotient hi σ
    rw [near_norm hx σ xm, near_norm hu' σ um] at norm
    let q : ℚ := (2*((a : ℚ)^2+8))/(2*((m : ℚ)^2+8))
    have qi : IsIntegral ℤ (q : ℂ) := by simpa [q] using norm
    have lb := norm_lower q qi (by dsimp [q]; positivity)
    have den : 0 < 2*((m : ℚ)^2+8) := by positivity
    have bound := (le_div_iff₀ den).mp lb
    have sq : (m : ℤ)^2 ≤ a^2 := by
      exact_mod_cast (show (m : ℚ)^2 ≤ (a : ℚ)^2 by linarith only [bound])
    have natSq : m^2 ≤ a.natAbs^2 := by
      exact_mod_cast (show (m : ℤ)^2 ≤ (a.natAbs : ℤ)^2 by simpa [Int.natCast_natAbs] using sq)
    exact le_antisymm habs ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp natSq)

end CatLib.RankThree
