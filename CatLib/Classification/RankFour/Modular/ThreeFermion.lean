/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:17:31 +08:00
-/
module

public import CatLib.Classification.RankFour.Modular.Primality
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.Modular.PositiveTwist

@[expose] public section

/-! # The three-fermion rule from twists

When all nonvacuum twists are minus one, the Gauss sum is two minus
the global dimension. Positivity and rank four force all dimensions
to be one. The real twists force all four labels to be self-dual.
-/

noncomputable section
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace ModularData.IsCongruenceData

/-- Real twists make the balancing sum real. Conjugation then fixes
each character, so every simple label is self-dual. -/
theorem dual_eq_of_real_twist {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ}
    {d θ : I → ℂ} {D γ : ℂ} (h : IsCongruenceData N dual one S d θ D γ)
    (ht : ∀ i, conj (θ i) = θ i) (i : I) : dual i = i := by
  apply h.div_dim_injective
  funext j
  simp only [h.pre.hddual]
  congr 1
  rw [h.pre.hsymm (dual i), ← h.conj_S, h.pre.hsymm j i]
  apply mul_left_cancel₀ (mul_ne_zero (h.pre.hθ0 i) (h.pre.hθ0 j))
  rw [h.pre.hθ]
  simpa only [map_mul, map_sum, map_natCast, ht, h.conj_dim] using
    congrArg (starRingEnd ℂ) (h.pre.hθ i j)

end ModularData.IsCongruenceData

namespace CatLib.RibbonStructure
open FusionCenter ModularData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "D" => fusionGlobalFPDim (C := C) ℂ

private theorem pointed_of_fermion_twists [Fintype I] (hm : r.IsModular ℂ)
    (pos : PositiveRibbon r) (hr : Fintype.card I = 4)
    (ht : ∀ i : I, i ≠ u → t i = -1) : IsPointedTensorCategory (C := C) := by
  classical
  have sum : ∑ i : I, d i ^ 2 = (D : ℂ) := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl I)]
    simp
    exact Finset.sum_congr rfl fun i _ => by rw [pos i]
  have g : ribbonGaussSum r = 2 - (D : ℂ) := by
    rw [ribbonGaussSum, ← sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ (fun i : I => d i ^ 2) (Finset.mem_univ u)]
    have eq : ∑ i ∈ Finset.univ.erase u, t i * d i ^ 2 =
        -∑ i ∈ Finset.univ.erase u, d i ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [ht i (Finset.mem_erase.mp hi).1, neg_one_mul]
    rw [eq, (premodularData r).hθ1, (premodularData r).hd1]
    ring
  have e := gaussSum_mul_conj r hm
  rw [g, sum] at e
  simp only [map_sub, map_ofNat, Complex.conj_ofReal] at e
  have real : (2-D)*(2-D) = D := by exact_mod_cast e
  have lower := rank_le_globalFPDim (C := C) ℂ
  rw [hr] at lower
  norm_num at lower
  apply (pointed_iff_globalFPDim_eq_rank ℂ).mpr
  rw [hr]
  norm_num
  nlinarith

/-- Recognition by the three nontrivial twists, with no assumption on
how the four simples were numbered. -/
theorem three_fermion (hm : r.IsModular ℂ) (pos : PositiveRibbon r)
    (hr : Nat.card I = 4) (ht : ∀ i : I, i ≠ u → t i = -1) :
    r.IsPrimeModular ℂ ∧ IsPointedTensorCategory (C := C) ∧
    FusionTable.Relabels (categoryRule ℂ C) (PrimeModularRule.entry .kleinFour).table := by
  classical
  let := SimpleClass.fintype ℂ C
  have rank : Fintype.card I = 4 := Nat.card_eq_fintype_card.symm.trans hr
  have p := pointed_of_fermion_twists hm pos rank ht
  have dim (i : I) : d i = 1 := by
    rw [pos, fusionFPDim_rep_of_invertible ℂ i (p _ inferInstance), Complex.ofReal_one]
  obtain ⟨γ, root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3 : ℕ))
  have h := congruenceData r hm root
  have inv (i : I) : IsInvertibleLabel (categoryRule ℂ C) (fusionDualClass ℂ) u i := by
    apply (h.forall_sum_eq_one_iff i).mp
    intro j
    have m := h.dim_mul_dim i j
    simp only [dim, mul_one, ← Nat.cast_sum] at m
    exact_mod_cast m.symm
  have prime : r.IsPrimeModular ℂ := by
    refine isPrimeModular_of_rank_four hm hr fun y ne hy _ => ⟨?_, ?_⟩
    · simpa only [hy] using inv y y ne
    · rw [ht y ne]
      norm_num
  have dual : ∀ i : I, fusionDualClass ℂ i = i := by
    apply h.dual_eq_of_real_twist
    intro i
    by_cases e : i = u
    · rw [e,h.pre.hθ1,map_one]
    · rw [ht i e,map_neg,map_one]
  have rule := h.fusionRuleEquiv_groupRule_zmod_two_prod_of_isStandardRule
    (prime.isStandardRule (by omega) (by omega)) rank inv dual
  exact ⟨prime,p,rule.trans PrimeModularRule.kleinFour_labels.symm⟩

end CatLib.RibbonStructure
