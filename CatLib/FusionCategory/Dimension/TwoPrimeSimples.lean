/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:23:38 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BurnsideSymmetric
public import CatLib.FusionCategory.SuperWitt.OddDimension
public import CatLib.FusionCategory.SuperWitt.TwoInvertibles
public import CatLib.Modular.RibbonDivisibility
public import CatLib.FusionRing.Grading.PrimePower

/-! # Simple dimensions when the global dimension has two prime factors

For an integral braided fusion category over ℂ, the divisibility theorem
for ribbon dimensions applies to the positive ribbon structure. Removing the
unit term in the sum of squared dimensions detects a simple with dimension
prime to a prescribed prime divisor of the global dimension (EGNO 9.15.7).
In a slightly degenerate category, EGNO 9.15.5 instead supplies an odd
simple outside the symmetric center (9.15.8).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- The FP dimension of a simple in an integral fusion category is a positive integer. -/
theorem IsIntegralFusion.exists_pos_nat {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
    [FusionCategory k C] (h : IsIntegralFusion (C := C) k) (i : SimpleClass C) :
    ∃ d : ℕ, 0 < d ∧ fusionFPDim k i.rep = d := by
  obtain ⟨z,hz⟩ := h i.rep
  have pos : 0 < z := by exact_mod_cast (hz ▸ fusionFPDim_rep_pos k i)
  exact ⟨z.toNat, by omega, hz.trans (by exact_mod_cast (Int.toNat_of_nonneg pos.le).symm)⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- For integral complex braided fusion categories, the integer dimension of
each simple divides the integer global dimension. Degeneracy is allowed. -/
theorem IsIntegralFusion.simple_dimension_dvd (h : IsIntegralFusion (C := C) ℂ)
    {N d : ℕ} (total : fusionGlobalFPDim (C := C) ℂ = N) (i : SimpleClass C)
    (dim : fusionFPDim ℂ i.rep = d) : d ∣ N := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨r, positive⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (h.isWeaklyIntegral ℂ))
  have globalDim : ∑ j, ribbonSimpleDimensionOver ℂ r j ^ 2 = (N : ℂ) := by
    have e := fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))
    simp only [Equiv.refl_apply] at e
    have e' := e.symm.trans total
    calc
      _ = ∑ j : SimpleClass C, (fusionFPDim ℂ j.rep : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (positive j)
      _ = (N : ℂ) := by exact_mod_cast e'
  have simpleDim : ribbonTrace ℂ r i.rep (𝟙 _) = (d : ℂ) :=
    (positive.dimension i.rep).trans (by exact_mod_cast dim)
  have quotient := ribbonDimension_div_simple ℂ r i.rep
  rw [globalDim, simpleDim] at quotient
  apply dvd_of_integral_natCast_div _ quotient
  have pos := fusionFPDim_rep_pos ℂ i
  rw [dim] at pos
  exact_mod_cast pos.ne'

/-- Removing the vacuum from the sum of squares leaves a term whose dimension
is prime to any chosen prime divisor of the global dimension. -/
theorem exists_nonunit_prime_to_dimension {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
    [FusionCategory k C] (integral : IsIntegralFusion (C := C) k) {N q : ℕ}
    (total : fusionGlobalFPDim (C := C) k = N) (prime : q.Prime) (divides : q ∣ N) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass k ∧ ∃ d : ℕ, fusionFPDim k i.rep = d ∧ d.Coprime q := by
  classical
  let := SimpleClass.fintype k C
  choose d pos hd using integral.exists_pos_nat
  let u := fusionUnitClass (C := C) k
  have du : d u = 1 := by
    have e := hd u
    rw [fusionFPDim_iso k (fusionUnitClassRepIso k), fusionFPDim_unit] at e
    exact_mod_cast e.symm
  have sum : ∑ i, d i ^ 2 = N := by
    have eq := fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))
    simp only [Equiv.refl_apply, hd] at eq
    exact_mod_cast eq.symm.trans total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), du, one_pow] at sum
  by_contra none
  have rest : q ∣ ∑ i ∈ Finset.univ.erase u, d i ^ 2 := by
    apply Finset.dvd_sum
    intro i hi
    apply dvd_pow (n := 2) _ (by decide)
    by_contra nd
    exact none ⟨i, Finset.ne_of_mem_erase hi, d i, hd i, (prime.coprime_iff_not_dvd.mpr nd).symm⟩
  rw [← sum] at divides
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right rest).mpr divides)

/-- The subcategory step in EGNO 9.15.7. If the global dimension is
`p^a q^b` with `b > 0`, either there is already a nonunit invertible
simple or EGNO 9.15.2 produces a nontrivial symmetric fusion subcategory. -/
theorem invertible_or_symmetric_of_two_prime_dimension (nd : IsMugerNondegenerate C)
    (integral : IsIntegralFusion (C := C) ℂ) {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : b ≠ 0) (total : fusionGlobalFPDim (C := C) ℂ = (p ^ a * q ^ b : ℕ)) :
    (∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep) ∨
      ∃ S : ClosedSimpleClasses ℂ C, ClosedSimpleClasses.trivial ℂ < S ∧ S ≤ S.centralizer := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨i, nonunit, d, dim, cop⟩ := exists_nonunit_prime_to_dimension integral total hq
    (dvd_mul_of_dvd_right (dvd_pow_self q hb) _)
  obtain ⟨e, _, eq⟩ := (Nat.dvd_prime_pow hp).mp
    ((cop.pow_right b).dvd_of_dvd_mul_right (integral.simple_dimension_dvd total i dim))
  cases e with
  | zero =>
    exact Or.inl ⟨i, nonunit, tensorInvertible_of_fusionFPDim_sq ℂ i (by simp [dim,eq])⟩
  | succ e =>
    exact Or.inr (exists_symmetric_of_prime_power_simple nd integral hp (Nat.succ_pos e) i (eq ▸ dim))

/-- The odd simple in EGNO 9.15.8 has nontrivial prime-power dimension if
the only invertibles are transparent and the global dimension is `2^a q^b`. -/
theorem SuperCenter.exists_odd_prime_power_simple (s : SuperCenter ℂ C)
    (integral : IsIntegralFusion (C := C) ℂ) (large : 2 < fusionGlobalFPDim (C := C) ℂ)
    {q a b : ℕ} (hq : q.Prime) (total : fusionGlobalFPDim (C := C) ℂ = (2 ^ a * q ^ b : ℕ))
    (two : Nat.card (Skeleton C)ˣ = 2) :
    ∃ i : SimpleClass C, ∃ e : ℕ, 0 < e ∧ fusionFPDim ℂ i.rep = (q ^ e : ℕ) ∧
      ¬ ∀ Y, Centralizes i.rep Y := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨i, d, odd, dim, outside⟩ := s.exists_odd_simple_outside_center integral large
  obtain ⟨e, _, eq⟩ := (Nat.dvd_prime_pow hq).mp
    ((odd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left (integral.simple_dimension_dvd total i dim))
  refine ⟨i, e, Nat.pos_of_ne_zero ?_, eq ▸ dim, outside⟩
  rintro rfl
  exact outside (s.invertible_is_transparent_of_card_two two (tensorInvertible_of_fusionFPDim_sq ℂ i (by simp [dim,eq])))

end CatLib
