/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:11:31 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Residues
public import CatLib.FusionCategory.Indicators.PerronFourier
public import CatLib.FusionCategory.Indicators.ReciprocalOrbit

/-! # Parity of the rational-row indicator in the quartic case

The second indicators are signs since the category is self-dual.
The rational-row indicator sum therefore has the parity of its
codegree. The trace across the other four rows is determined by the
unit column.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

namespace PerfectQuartic
open FusionCenter
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "σ" => dimensionFieldLift C

local notation "X" => perronReciprocal C
set_option quotPrecheck false
local notation "Xr" => (fun g : dimensionField C ≃ₐ[ℚ] dimensionField C =>
  (g (perronReciprocal C) : ℂ).re)

namespace RationalRow
variable (r : RationalRow C)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

local notation "Y" => indicatorPerron p hs hp
local notation "Q" => ∑ g : dimensionField C ≃ₐ[ℚ] dimensionField C,
  (g (indicatorPerron p hs hp) : ℂ).re

local notation "ρ" i => r.χ (GrothendieckRing.of (SimpleClass.rep (i : SimpleClass C)))
local notation "ν" i => secondIndicator p (SimpleClass.rep (i : SimpleClass C))

private theorem parity : ∃ n : ℤ, (∑ i : I, (ν i) * (ρ i)) = (n : ℂ) ∧
    (2 : ℤ) ∣ (r.f : ℤ)-n := by
  have signed (i : I) : ∃ b : ℤ, (ν i) * (ρ i) = (b : ℂ) ∧
      (ρ i) * conj (ρ i) = (b : ℂ)^2 := by
    obtain ⟨u, e⟩ := r.integral (GrothendieckRing.of i.rep)
    have self := quartic_self_dual r.rank r.irr r.deg i
    have iso := eqToIso (congrArg SimpleClass.rep self.symm) ≪≫ fusionDualClassRepIso ℂ i
    rcases secondIndicator_selfDual p i.rep iso with h | h
    · exact ⟨u, by simp [h, ← e], by simp [← e, sq]⟩
    · exact ⟨-u, by simp [h, ← e], by simp [← e, sq]⟩
  choose b val norm using signed
  have f : (r.f : ℤ) = ∑ i : I, (b i)^2 := by
    have c := cross_character r.χ r.χ
    simp only [norm, ite_true, r.codegree] at c
    exact_mod_cast c.symm
  refine ⟨∑ i, b i, by rw [Int.cast_sum]; exact sum_congr rfl (fun i _ => val i), ?_⟩
  rw [f, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have h : Even ((b i)^2-b i) := by simp [Int.even_sub, Int.even_pow]
  exact h.two_dvd

private theorem trace_relation :
    (∑ g : G, (g Y : ℂ)) + (∑ i : I, (ν i) * (ρ i)) / r.f = 1 := by
  have fixed (g : G) (i : I) : σ g (ν i) = (ν i) := by
    rcases secondIndicator_simple p i.rep with h | h | h <;> simp [h]
  simp only [← dimensionFieldLift_apply, indicatorPerron_val, map_div₀, map_sum,
    map_mul, fixed, sum_div]
  rw [sum_comm, ← sum_add_distrib]
  have unit : (ν o) = 1 := by
    rw [secondIndicator_iso p (fusionUnitClassRepIso ℂ), secondIndicator_unit]
  calc
    _ = ∑ i : I, if i = o then (1 : ℂ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      have h := quartic_unit_column r.rank r.irr r.deg σ (dimensionFieldLift_apply C)
        r.χ r.fixed i
      rw [r.codegree] at h
      simp only [mul_div_assoc, ← mul_sum, ← mul_add, h]
      split
      next e => rw [e, unit, mul_one]
      next => rw [mul_zero]
    _ = 1 := by simp

theorem indicator_parity :
    ∃ n : ℤ, Q + n / (r.f : ℝ) = 1 ∧ (2 : ℤ) ∣ (r.f : ℤ)-n := by
  obtain ⟨n, en, h⟩ := r.parity p
  refine ⟨n, ?_, h⟩
  have t := r.trace_relation p hs hp
  rw [en] at t
  have hreal := congrArg Complex.re t
  rw [Complex.add_re, Complex.re_sum, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.one_re] at hreal
  exact hreal

theorem sum_mass : ∑ g : G, Xr g = 1 - (r.f : ℝ)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  simp only [perronReciprocal_real]
  simp only [perronReciprocal_orbit]
  exact r.mass

private theorem low {f : ℕ} {q : ℝ}
    (bound : 2*|(1-(f:ℝ)⁻¹)-4/5| + 2*(4/5) - 1 ≤ q)
    (data : ∃ n : ℤ, q + n/(f:ℝ) = 1 ∧ (2 : ℤ) ∣ (f:ℤ)-n) :
    (f = 4 → 1 ≤ q) ∧ (f = 5 → 4/5 ≤ q) ∧ 2*(1-(f:ℝ)⁻¹)-1 ≤ q := by
  obtain ⟨n, e, par⟩ := data
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    norm_num at e bound par
    have u : (n : ℝ) < 2 := by linarith
    have v : n < 2 := by exact_mod_cast u
    have l : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    linarith
  · rintro rfl
    norm_num at e bound par
    have u : (n : ℝ) < 3 := by linarith
    have v : n < 3 := by exact_mod_cast u
    have l : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith
  · linarith only [bound, le_abs_self ((1-(f:ℝ)⁻¹)-4/5)]

theorem indicator_bounds :
    (r.f = 4 → 1 ≤ Q) ∧ (r.f = 5 → 4/5 ≤ Q) ∧
    2*(1-(r.f:ℝ)⁻¹) - 1 ≤ Q := by
  refine low ?_ (r.indicator_parity p hs hp)
  have b := (perron_trace_bounds p hs hp).2
  rw [r.deg, r.rank, r.sum_mass] at b
  exact_mod_cast b

end RationalRow
end PerfectQuartic
end CatLib.RankFive
