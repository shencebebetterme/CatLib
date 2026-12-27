/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:22:04 +08:00
-/
module

public import CatLib.ModularFunctor.LevelThree
public import CatLib.NumberTheory.RationalCircleCharacter
public import CatLib.LinearAlgebra.IntegralForm.ParityReciprocity
public import CatLib.LinearAlgebra.IntegralForm.BinaryLinking

/-! # The level-three formula in terms of the linking pairing

The surgery convention assigns the negative inverse to a nonsingular
matrix. After reciprocity, conjugation turns this sign into the positive
exponential of the linking pairing. The radical contributes one factor
of `√2` per free generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.CyclicSurgery
open Matrix Complex IntegralForm
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℤ}
    {G : Type*} [AddCommGroup G] {φ : (ι → ℤ) →+ G}
    {l : AddCommGroup.torsion G →+ AddCommGroup.torsion G →+ AddCircle (1 : ℚ)}

/-- Vanishing depends only on the diagonal of the linking pairing on
the subgroup killed by two. -/
theorem levelThree_eq_zero_iff_self (ha : A.IsSymm) (h : A.Presents φ)
    (hl : A.PresentsLinkingPairing φ l) :
    normalizedScalar (N := 2) levelThreeRoot A = 0 ↔
      ∃ a : AddCommGroup.torsion G, (2 : ℤ) • a = 0 ∧ l a a ≠ 0 := by
  rw [levelThree_eq_zero_iff ha, hl.exists_nonzero_self_iff h]

/-- The inverse form on a nonsingular presentation computes the scalar. -/
theorem levelThree_of_det_ne_zero (ha : A.IsSymm) (hd : A.det ≠ 0)
    [Fintype A.integralCokernel] :
    normalizedScalar (N := 2) levelThreeRoot A =
      (Real.sqrt (A.det.natAbs : ℕ) : ℂ)⁻¹ * conj (∑ x, linkingWeight ha hd x) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  rw [levelThree_eq ha, sum_parityWeight ha hd, exp_neg]
  field_simp

/-- The full dual sum for a possibly singular presentation. It uses the
linking pairing on rational classes directly, so no choice of lifts enters. -/
theorem levelThree_eq_linking (ha : A.IsSymm) (h : A.Presents φ)
    (hl : A.PresentsLinkingPairing φ l) :
    normalizedScalar (N := 2) levelThreeRoot A =
      (Real.sqrt 2 : ℂ) ^ Module.finrank ℤ G *
      (Real.sqrt (Nat.card (AddCommGroup.torsion G)) : ℂ)⁻¹ *
      ∑ᶠ x, rationalCircleChar (l x x) := by
  classical
  obtain ⟨r, B, hB, hb, hc, e, he⟩ := hl.decompose ha h
  have := finite_integralCokernel hb
  let : Fintype B.integralCokernel := Fintype.ofFinite _
  let : Fintype (AddCommGroup.torsion G) := Fintype.ofEquiv _ e.toEquiv
  have hs : conj (∑ x, linkingWeight hB hb x) =
      ∑ᶠ x, rationalCircleChar (l x x) := by
    rw [map_sum, finsum_eq_sum_of_fintype]
    refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    change _ = rationalCircleChar (l (e (Submodule.Quotient.mk y)) (e (Submodule.Quotient.mk y)))
    rw [linkingWeight_mk, conj_expPiI, he, rationalCircleChar_coe, mul_neg]
  have ht : Nat.card (AddCommGroup.torsion G) = B.det.natAbs :=
    (Nat.card_congr e.toEquiv.symm).trans (natCard_integralCokernel hb)
  have hk := linkingGaussSum_of_presentation (N := 2) levelThreeRoot ha h
  rw [← linkingGaussSum_of_congruent (N := 2) I_pow_four I_pow_four ha hc,
    linkingGaussSum_fromBlocks I_ne_zero, linkingGaussSum_zero, Fintype.card_fin,
    linkingGaussSum_of_finite (N := 2) levelThreeRoot hB (presents_integralCokernel B),
    levelThree_of_det_ne_zero hB hb, hs, Nat.cast_two, Nat.cast_two] at hk
  refine mul_left_cancel₀ (pow_ne_zero (Module.finrank ℤ G)
    (show (Real.sqrt 2 : ℂ) ≠ 0 by simp)) ?_
  rw [← hk, ht, show (2 : ℂ) = (Real.sqrt 2 : ℂ) ^ 2 by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat], sq, mul_pow]
  ring

/-- The conventional exponential formula for any choice of rational lifts
of the diagonal values of the pairing. -/
theorem levelThree_eq_exp_sum (ha : A.IsSymm) (h : A.Presents φ)
    (hl : A.PresentsLinkingPairing φ l) (f : AddCommGroup.torsion G → ℚ)
    (hf : ∀ x, (f x : AddCircle (1 : ℚ)) = l x x) :
    normalizedScalar (N := 2) levelThreeRoot A =
      (Real.sqrt 2 : ℂ) ^ Module.finrank ℤ G *
      (Real.sqrt (Nat.card (AddCommGroup.torsion G)) : ℂ)⁻¹ *
      ∑ᶠ x, cexp (2 * Real.pi * I * f x) := by
  rw [levelThree_eq_linking ha h hl]
  simp_rw [← hf, rationalCircleChar_eq_exp]

/-- Torsion-free groups contribute only the free-rank factor. -/
theorem levelThree_of_torsionFree [IsAddTorsionFree G] (ha : A.IsSymm) (h : A.Presents φ) :
    normalizedScalar (N := 2) levelThreeRoot A = (Real.sqrt 2 : ℂ) ^ Module.finrank ℤ G := by
  obtain ⟨l, hl, _⟩ := h.existsUnique_linkingPairing ha
  have : Subsingleton (AddCommGroup.torsion G) := by
    rw [AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance]
    infer_instance
  rw [levelThree_eq_linking ha h hl, finsum_eq_single _ 0
    (fun x hx => (hx (Subsingleton.elim x 0)).elim)]
  simp [Nat.card_unique]

end CatLib.ModularFunctor.CyclicSurgery
