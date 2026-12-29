/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:05:39 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeDataLift
public import CatLib.Modular.ProductLift
public import CatLib.FusionCategory.MugerRank

/-! # Completeness of the marked modular data through rank five

A bijection preserving the vacuum, the unnormalized S-matrix and all
twists is induced by a complex-linear ribbon equivalence. The proof
allows arbitrary signs of the ribbon dimensions. If both ribbons are
positive, preservation of the vacuum follows from S itself.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  ClosedSimpleClasses.ExactFactorization.subBraided

namespace ModularDataEquiv

private theorem ranks {a b n : ℕ} (h : a * b = n ∧ a < n ∧ b < n) (le : n ≤ 5) :
    a = 2 ∧ b = 2 := by
  obtain ⟨u,v,w⟩ := h
  have ha : a < 5 := by omega
  interval_cases a <;> omega

private theorem lift_small {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {s : RibbonStructure D} (e : ModularDataEquiv ℂ r s)
    (hm : r.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 5) : e.Lifts := by
  classical
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  by_cases lo : 2 ≤ Nat.card (SimpleClass C)
  · by_cases prime : ∀ P : ClosedSimpleClasses ℂ C, (r.pullback P.property.ι).IsModular ℂ →
        P = ClosedSimpleClasses.trivial ℂ ∨ P = ⊤
    · have p : r.IsPrimeModular ℂ := ⟨hm,prime⟩
      rw [Nat.card_eq_fintype_card] at lo hc
      exact e.lifts_of_standard_rule hm (p.isStandardRule lo hc)
    push Not at prime
    obtain ⟨P,hP,a,b⟩ := prime
    let Q := (e.rules hm).subcategories.symm P
    have h : P = (e.rules hm).pull Q := ((e.rules hm).subcategories.apply_symm_apply P).symm
    obtain ⟨x,y⟩ := ranks (P.rank_factors hP a b) hc
    have hz := P.modular_centralizer r hm hP
    rw [← ClosedSimpleClasses.restrictRibbon_eq_pullback] at hP hz
    exact e.lifts_of_centralizer hm h hP
      ((e.restrict hm P Q h).lifts_of_rank_two hP x)
      ((e.restrict hm _ _ (e.centralizer_eq hm P Q h)).lifts_of_rank_two hz y)
  · rw [Nat.card_eq_fintype_card] at lo
    let : Subsingleton (SimpleClass C) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let A := modularDatumOfRibbon ℂ r hm
    apply e.lifts_of_pointed hm
    apply (categorificationOfRibbon ℂ r hm).pointed_iff_dim_sq.mpr
    intro i
    change A.S A.vacuum i ^ 2 = 1
    rw [Subsingleton.elim i A.vacuum,A.dim_vacuum,one_pow]

end ModularDataEquiv

variable {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {s : RibbonStructure D}

/-- Completeness with the prescribed labels and no universe restriction
on either category. Only the source needs to be assumed modular. -/
theorem ModularDataEquiv.lifts_of_rank_le_five (e : ModularDataEquiv ℂ r s)
    (hm : r.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 5) : e.Lifts := by
  obtain ⟨A,c,a,⟨F⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  obtain ⟨B,d,b,⟨G⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ D
  let f := transport F.symm r
  let g := transport G.symm s
  have m := f.modular_iff.mp hm
  have n : Nat.card (SimpleClass A) ≤ 5 := (Nat.card_congr f.labels).symm.trans_le hc
  exact e.lifts_of_transport (transport_lifts F.symm r) (transport_lifts G.symm s)
    (lift_small ((f.symm.trans e).trans g) m n)

namespace RibbonStructure

/-- Up to ribbon equivalence, a category of rank at most five is
determined by S and the twists together with the distinguished vacuum. -/
theorem equivalent_iff_modularDataEquiv (hm : r.IsModular ℂ)
    (hc : Nat.card (SimpleClass C) ≤ 5) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔ Nonempty (ModularDataEquiv ℂ r s) := by
  rw [← equivalentOver_iff_isRibbonEquivalent ℂ r s]
  constructor
  · rintro ⟨E,t⟩
    exact ⟨ModularDataEquiv.ofPreservesTwist ℂ r s E t⟩
  · rintro ⟨e⟩
    exact (e.lifts_of_rank_le_five hm hc).equivalent

/-- Positivity permits the unmarked formulation. -/
theorem equivalent_iff_same_data_of_positive (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (hm : r.IsModular ℂ) (hn : s.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 5) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔
      TensorCategory.HaveSameModularData ℂ r.θ s.θ :=
  (equivalent_iff_modularDataEquiv hm hc).trans (haveSameModularData_iff hr hs hn).symm

end RibbonStructure
end CatLib
