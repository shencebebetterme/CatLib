/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:39:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorDivisor
public import CatLib.FusionCategory.Frobenius.JointObstruction
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Descending indicator congruences to an arbitrary integral ideal

The twists need not belong to the field of pivotal dimensions.
Cancelling a complementary ideal lets us use all scalar divisibility
tests without adjoining the twists to the finite quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C

namespace Residue
open scoped NumberField

theorem ideal_transfer (K : IntermediateField ℚ ℂ) [NumberField K]
    (A : Ideal (𝓞 K)) {x : 𝓞 K} (hx : x ∈ A) (nx : emb K x ≠ 0)
    {ι : Type*} (y : ι → 𝓞 K) (b : 𝓞 K)
    (transfer : ∀ a : ℂ, (∀ i, IsIntegral ℤ (emb K (y i) / a)) → IsIntegral ℤ (emb K b / a))
    (hy : ∀ i, y i ∈ A) : b ∈ A := by
  obtain ⟨L,hL⟩ := Ideal.dvd_span_singleton.mpr hx
  have pos : 0 < L := by
    apply bot_lt_iff_ne_bot.mpr
    intro e
    have zero : x = 0 := by
      have mem : x ∈ (Ideal.span {x} : Ideal (𝓞 K)) := Ideal.subset_span rfl
      simpa [hL,e] using mem
    exact nx (by rw [zero,map_zero])
  apply Ideal.dvd_span_singleton.mp
  apply Ideal.dvd_iff_le.mpr
  rw [← mul_le_mul_iff_of_pos_left pos,mul_comm L,mul_comm L,← hL]
  apply Ideal.mul_le.mpr
  intro t ht r hr
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ht
  have dv : x ∣ b*r := by
    rw [divides_iff K _ _ nx,map_mul,← div_div_eq_mul_div]
    apply transfer
    intro i
    rw [div_div_eq_mul_div,← map_mul,← divides_iff K _ _ nx,← Ideal.mem_span_singleton,hL]
    exact Ideal.mul_mem_mul (hy i) hr
  rw [mul_right_comm]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left dv _)

end Residue
end CatLib.Frobenius.Tower
