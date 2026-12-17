/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:16:17 +08:00
-/
module

public import CatLib.FusionRing.Grading.GradedFPDimension
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Cyclic quotients of gradings in prime-power dimension (EGNO 9.14.1)

The order of a faithful grading divides an integral global dimension, since
the dimension of its neutral component is an algebraic integer. In
prime-power dimension any nontrivial grading therefore admits a faithful
cyclic quotient grading of order p.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Module Finset
open scoped Classical

/-- A rational quotient of two natural numbers is an algebraic integer
only if its denominator divides its numerator. -/
theorem dvd_of_integral_natCast_div {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (hb : b ≠ 0) (h : IsIntegral ℤ ((a : K) / (b : K))) : b ∣ a := by
  have rat : IsIntegral ℤ ((a : ℚ) / b) :=
    (isIntegral_ratCast_iff (K := K)).mp (by simpa only [Rat.cast_div,Rat.cast_natCast] using h)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  change (z : ℚ) = (a : ℚ) / b at hz
  have eq := (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mp hz
  have eq' : z * b = (a : ℤ) := by exact_mod_cast eq
  exact_mod_cast (show (b : ℤ) ∣ a from ⟨z,by rw [mul_comm,eq']⟩)

/-- A nontrivial finite p-group has a cyclic quotient of order p. -/
theorem exists_cyclic_quotient_of_isPGroup {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (pg : IsPGroup p G) :
    ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f := by
  let : Fact p.Prime := ⟨hp⟩
  let := pg.isNilpotent
  obtain ⟨N, hn, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  let : N.Normal := Subgroup.NormalizerCondition.normal_of_coatom N Group.normalizerCondition_of_isNilpotent hn
  have card : Nat.card (G ⧸ N) = p := N.index_eq_card ▸ (pg.isCoatom_iff_index_eq_prime.mp hn)
  have pc : Nat.card (Multiplicative (ZMod p)) = p := by simp [Nat.card_eq_fintype_card]
  let e := mulEquivOfPrimeCardEq (G := G ⧸ N) (G' := Multiplicative (ZMod p)) card pc
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' N),
    e.surjective.comp (QuotientGroup.mk'_surjective N)⟩

namespace BasedRingData
variable {ι A G : Type*} [Ring A] [Fintype ι] [Group G] (B : BasedRingData ι A)
  (d : B.toPositiveBasis.Grading G)

/-- The group order of a faithful grading divides any integer global FP dimension. -/
theorem card_grading_dvd (unit : B.IsUnital) (faithful : Function.Surjective d.degree) {N : ℕ}
    (dim : B.globalFPDim = (N : ℝ)) : Nat.card G ∣ N := by
  let := Finite.of_surjective _ faithful
  let := Fintype.ofFinite G
  have pos : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have eq := B.globalFPDim_eq_card_mul_neutral d unit faithful
  rw [dim] at eq
  rw [Nat.card_eq_fintype_card]
  apply dvd_of_integral_natCast_div Fintype.card_ne_zero (K := ℝ)
  rw [(div_eq_iff pos).mpr (eq.trans (mul_comm ..))]
  apply IsIntegral.sum
  intro i _
  split
  · exact (B.fpDim_integral unit (B.isTransitive_of_unital unit) _).pow 2
  · exact isIntegral_zero

/-- Once a nontrivial grading is known, its order-p quotient gives the
faithful grading in EGNO 9.14.1. No categorical hypotheses are required. -/
theorem exists_prime_grading [Nontrivial G] (unit : B.IsUnital)
    (faithful : Function.Surjective d.degree) {p n : ℕ} (hp : p.Prime)
    (dim : B.globalFPDim = ((p ^ n : ℕ) : ℝ)) :
    ∃ q : B.toPositiveBasis.Grading (Multiplicative (ZMod p)), Function.Surjective q.degree := by
  let := Finite.of_surjective _ faithful
  let := Fact.mk hp
  obtain ⟨f,hf⟩ := exists_cyclic_quotient_of_isPGroup hp
    (isPGroup_iff_card_dvd_pow.mpr ⟨n,B.card_grading_dvd d unit faithful dim⟩)
  exact ⟨⟨f ∘ d.degree, fun i j l h => (congrArg f (d.mul_degree i j l h)).trans (map_mul ..)⟩,
    hf.comp faithful⟩

end BasedRingData
end CatLib

