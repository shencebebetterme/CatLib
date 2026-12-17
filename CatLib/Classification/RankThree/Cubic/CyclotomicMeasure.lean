/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Cubic.CyclotomicComplex
public import CatLib.Classification.RankThree.Moments.Moments

/-! # The cubic codegree bound from the signed center moments

Average the complex moment identities over the three cyclotomic-fixing lifts
and take real parts to obtain the positive measure of Proposition 4.1.
The twelve-object sector enters through its rational mass and squared twists.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankThree

open Matrix IntermediateField
open scoped Matrix IntermediateField

variable {ι : Type*} [Fintype ι]

/-- Real moments of the Galois-averaged measure are the real parts of the
corresponding sums of Galois conjugates. -/
theorem moment_galois_average (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (w θ : ι → ℂ)
    (hw : ∀ i b, (τ i (w b)).im = 0)
    (hθ : ∀ b, ∃ m : ℕ, 0 < m ∧ θ b ^ m = 1) (n : ℕ) :
    moment (fun p : Fin 3 × ι => (τ p.1 (w p.2)).re)
      (fun p : Fin 3 × ι => (τ p.1 (θ p.2)).re) n =
      (∑ i, τ i (∑ b, w b * θ b ^ n)).re := by
  simp only [moment, Fintype.sum_prod_type, map_sum, map_mul, map_pow, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨m,hm,eq⟩ := hθ b
  have pow : τ i (θ b) ^ m = 1 := by rw [← map_pow, eq, map_one]
  have norm : Complex.normSq (τ i (θ b)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one pow hm.ne', one_pow]
  rw [cosinePower_re _ norm, Complex.mul_re, hw i b, zero_mul, sub_zero]

/-- Cubicity excludes both near-group orientations. The cubic bound then
singles out the SO(3) level-five table up to the ordering of its generators. -/
theorem Parameters.cubic_parameters_of_bound (p : Parameters) (hc : p.IsCubic)
    (bound : 2*p.c ≤ 7*p.b) : p.k = 1 ∧ p.l = 1 ∧ p.m + p.n = 1 := by
  apply p.cubic_parameters _ (Nat.pos_of_ne_zero (fun hl => p.not_cubic_of_zero_l hl hc)) bound
  apply Nat.pos_of_ne_zero
  intro hk
  obtain ⟨hl, hm⟩ := p.swap.near_group hk
  change p.l = 1 at hl
  change p.m = 0 at hm
  have degree : (p.codegreePolynomial.map (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),
      ← p.casimir_charpoly]
    simp
  apply hc.not_isRoot_of_natDegree_ne_one (by omega) (x := (2 : ℚ))
  simp [Polynomial.IsRoot, Parameters.codegreePolynomial, Parameters.b, Parameters.c, hk, hl, hm]
  ring

/-- Proposition 4.1 reduces to the center's scalar indicator identities and
the forced sector calculation. The positivity, normalization, and torsion
hypotheses express the center weights and squared twists. -/
theorem cubic_bound_of_signed_center_identities
    (P : Parameters) {k l m n : ℤ} {a : Fin 3 → ℂ} (ha : SignedCharacter k l m n a)
    (hd : a ⬝ᵥ a ≠ 0)
    (degree : Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range a)) = 3)
    (w θ : ι → ℂ) (norm : ∑ b, w b = 1)
    (positive : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) b, 0 ≤ (σ (w b)).re ∧ (σ (w b)).im = 0)
    (torsion : ∀ b, ∃ m : ℕ, 0 < m ∧ θ b ^ m = 1)
    (ν : ℕ → Bool → Fin 3 → ℂ)
    (field : ∀ r, 1 ≤ r → r ≤ 6 → ∀ b j, ν r b j ∈ indicatorField ℂ r)
    (unit : ∀ r, 1 ≤ r → r ≤ 6 → ν r false 0 = 1 ∧ ν r true 0 = -1)
    (induction : ∀ r, 1 ≤ r → r ≤ 6 →
      ∑ b, w b * θ b ^ r = (∑ j, (a j / (a ⬝ᵥ a)) * (ν r false j - ν r true j)) / 2)
    (s : Finset ι) (support : ∀ b ∈ s, θ b = 1) (b' c' : ℤ)
    (comparison : (b' : ℝ)/c' ≤ (P.b : ℝ)/P.c)
    (mass : ∑ b ∈ s, w b = ((1-2*(P.b : ℚ)/P.c + (1-2*(b' : ℚ)/c'))/2 : ℚ)) :
    2*P.c ≤ 7*P.b ∧ (P.IsCubic → P.k = 1 ∧ P.l = 1 ∧ P.m + P.n = 1) := by
  classical
  suffices bound : 2*P.c ≤ 7*P.b from ⟨bound, fun hc => P.cubic_parameters_of_bound hc bound⟩
  let L := IntermediateField.adjoin ℚ (Set.range a)
  obtain ⟨σ,τ,hτ,fix⟩ := three_complex_lifts L degree
  let W (p : Fin 3 × ι) := (τ p.1 (w p.2)).re
  let R (p : Fin 3 × ι) := (τ p.1 (θ p.2)).re
  have mom (r : ℕ) : moment W R r = (∑ i, τ i (∑ b, w b * θ b^r)).re :=
    moment_galois_average τ w θ (fun i b => (positive (τ i) b).2) torsion r
  apply cubic_bound_of_moments P b' c' W R (fun p => (positive (τ p.1) p.2).1) (Finset.univ ×ˢ s)
  · intro p hp
    have eq := support p.2 (Finset.mem_product.mp hp).2
    simp [R,eq]
  · rw [mom]
    simp [norm]
  · intro r hr hr'
    rw [mom,induction r hr hr']
    have avg := ha.average_indicator_pair hd L rfl σ τ hτ (ν r)
      (fun i b j => fix i r hr hr' ⟨_,field r hr hr' b j⟩) (unit r hr hr')
    rw [avg, Complex.one_re]
  · exact comparison
  · rw [Finset.sum_product]
    simp only [W, ← Complex.re_sum, ← map_sum, mass, map_ratCast]
    push_cast
    simp
    ring_nf
    exact le_rfl

end CatLib.RankThree
