/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:27:30 +08:00
-/
module

public import CatLib.Classification.RankFive.Indicators
public import CatLib.Classification.RankFive.FixedSimples
public import CatLib.Classification.RankFive.NoKleinTwenty
public import CatLib.Classification.RankFive.Integral.DegreeVectors
public import CatLib.Classification.RankFive.Integral.FixedTest
public import CatLib.Classification.RankFive.Integral.FortyEight
public import CatLib.Classification.RankFive.Integral.OddTest
public import CatLib.Classification.RankFive.Integral.OneTwenty

/-! # The nine integral fusion rules of rank five

This is the integral part of S. Palcoux, *Grothendieck rings of complex
fusion categories: rank 5*, §8. The argument starts from the ordinary
class equation and the finiteness bound. Five residual tables violate
the indicator formula, five violate divisibility for prime-order fixed
points, and the last three fail the center tests at orders 20, 48 and 120.
Neither a braiding nor a choice of spherical structure is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

namespace Integral

variable {q : Record} (w : Numbered C q)

include w in
private theorem Numbered.exclude_odd {t : OddTest} (test : t.Valid q) : False := by
  let := SimpleClass.fintype ℂ C
  have rank := (Fintype.card_congr w.e.symm).trans (Fintype.card_fin _)
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C w.weakly_integral
  obtain ⟨χ,f,hf,odd,contra⟩ := w.odd_violation p t test
  exact contra (odd_codegree_indicator rank p hs χ hf odd)

include w in
private theorem Numbered.exclude_fixed {p : ℕ} (test : q.FixedTest p) (prime : p.Prime) :
    False := by
  let := SimpleClass.fintype ℂ C
  have rank := (Fintype.card_congr w.e.symm).trans (Fintype.card_fin _)
  obtain ⟨card,fix,i,ne,nd⟩ := w.fixed_violation test
  have pu := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w.weakly_integral
  exact nd ((integral_of_fixed_prime rank pu prime card fix).2 i ne)

/-- Even without braiding, none of the seven residual tables of the
simple-divisibility sieve can occur. -/
theorem Witness.impossible {r : Residual} (x : Witness C r) : False := by
  cases r with
  | klein20 => exact no_klein20 x.e x.rule
  | dim48 => exact x.not_dim48
  | dim78 => exact x.exclude_odd valid78
  | dim110 => exact x.exclude_odd valid110
  | dim156 => exact x.exclude_odd valid156
  | dim240 => exact x.exclude_fixed fixed240 (by decide)
  | dim1806 => exact x.exclude_odd valid1806

/-- The six further candidates of the unrestricted sieve are also impossible. -/
theorem Extra.impossible {a : Extra} (x : Numbered C a.record) : False := by
  cases a with
  | dim28 => exact x.exclude_fixed fixed28 (by decide)
  | dim40 => exact x.exclude_fixed fixed40 (by decide)
  | dim70 => exact x.exclude_odd valid70
  | dim120 => exact x.not_dim120
  | dim140 => exact x.exclude_fixed fixed140 (by decide)
  | dim312 => exact x.exclude_fixed fixed312 (by decide)

/-- Recognition in any complex fusion category, including the two
integral fusion rules that cannot carry a braiding. -/
theorem classification :
    (Nat.card (SimpleClass C) = 5 ∧ IsIntegralFusion (C := C) ℂ) ↔
      ∃! m, m ∈ integralTensorModels ∧ Relabels (categoryRule ℂ C) (table m) := by
  constructor
  · rintro ⟨rank,int⟩
    let := SimpleClass.fintype ℂ C
    rw [Nat.card_eq_fintype_card] at rank
    apply unique_model
    rcases unrestricted_sieve rank int with h|⟨_,⟨x⟩⟩|⟨_,⟨x⟩⟩
    · exact h
    · exact x.impossible.elim
    · exact (Extra.impossible x).elim
  · rintro ⟨m,⟨mem,rel⟩,_⟩
    obtain ⟨e,_⟩ := rel.exists_categoryTable
    exact ⟨(Nat.card_congr e.symm).trans (Nat.card_fin 5),
      rel.integral_iff.mpr (integralTensor_dimensions mem)⟩

/-- Dimension determines the group row, with one other possible table
at order eight and one at order twenty-four. -/
theorem classification_order (rank : Nat.card (SimpleClass C) = 5)
    (int : IsIntegralFusion (C := C) ℂ) :
    ∃! r : IntegralRule, fusionGlobalFPDim (C := C) ℂ = r.order ∧
      (Relabels (categoryRule ℂ C) r.table ∨
        (r = .tyKlein ∧ Relabels (categoryRule ℂ C) (table .tyC4)) ∨
        (r = .repS4 ∧ Relabels (categoryRule ℂ C) (table .lpr24))) := by
  apply existsUnique_of_exists_of_unique
  · obtain ⟨m,⟨mem,h⟩,_⟩ := classification.mp ⟨rank,int⟩
    rcases (mem_integralTensorModels m).mp mem with ⟨r,rfl⟩|rfl|rfl
    · exact ⟨r,h.category_globalFPDim.trans r.global_dimension,.inl h⟩
    · exact ⟨.tyKlein,h.category_globalFPDim.trans
        (tyC4_character.global_eq_nat IntegralRule.tyKlein.order_eq_sum.symm),
        .inr (.inl ⟨rfl,h⟩)⟩
    · exact ⟨.repS4,h.category_globalFPDim.trans
        (Lpr24.table_character.global_eq_nat IntegralRule.repS4.order_eq_sum.symm),
        .inr (.inr ⟨rfl,h⟩)⟩
  · intro r s hr hs
    exact IntegralRule.order_injective (Nat.cast_injective (R := ℝ) (hr.1.symm.trans hs.1))

end Integral

/-- The integral branch of the rank-five classification. -/
theorem integral_coverage [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C) = 5)
    (integral : IsIntegralFusion (C := C) ℂ) :
    ∃ m : Model, Relabels (categoryRule ℂ C) (table m) := by
  obtain ⟨m,⟨_,h⟩,_⟩ :=
    Integral.classification.mp ⟨Nat.card_eq_fintype_card.trans rank,integral⟩
  exact ⟨m,h⟩

end CatLib.RankFive
