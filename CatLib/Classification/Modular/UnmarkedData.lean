/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:24:28 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.Vacuum
public import CatLib.Classification.Modular.DataLift

/-! # Classification by unmarked S and T through rank five

An unmarked matching determines a braided equivalence and a translation
by a self-inverse object of trivial twist. The equivalence preserves the
ribbon after exactly that translation. If the unit is the only such
object, the original permutation already lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
  {r : RibbonStructure C} {s : RibbonStructure D}

local notation "u" => fusionUnitClass (C := C) ℂ

/-- A prescribed matching of both unmarked matrices is a braided
equivalence on simple classes followed by tensoring with the image of
the vacuum. The same object corrects the twist on the target. -/
theorem ModularDataEquiv.lift_unmarked (hr : r.IsModular ℂ) (hs : s.IsModular ℂ)
    (hc : Nat.card (SimpleClass C) ≤ 5) (e : SimpleClass C ≃ SimpleClass D)
    (a : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j))
    (t : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i)) :
    let x := e u
    twistScalar ℂ s x = 1 ∧
      ∃ (hx : Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ D)) (E : LinearBraidedEquivalence ℂ C D),
        TensorCategory.PreservesTwist E.equiv.functor r.θ (s.translate x hx).θ ∧
        (SimpleClass.equivOfEquivalence E.equiv).trans (tensorSimplePerm x.rep hx.some) = e := by
  intro x
  have hx := SMatrixEquiv.vacuum_square hr hs e a
  obtain ⟨E,w,h⟩ := (correctVacuum e a t hx).lifts_of_rank_le_five hr hc
  refine ⟨(t u).symm.trans (twistScalar_vacuum_over ℂ r),hx,E,w,?_⟩
  rw [h]
  ext i
  exact (tensorSimplePerm x.rep hx.some).apply_symm_apply _

/-- The precise ambiguity of unmarked modular data in low rank. -/
theorem RibbonStructure.same_data_iff_translated_equivalence
    (hr : r.IsModular ℂ) (hs : s.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 5) :
    TensorCategory.HaveSameModularData ℂ r.θ s.θ ↔
      ∃ (x : SimpleClass D) (hx : Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ D)),
        twistScalar ℂ s x = 1 ∧ TensorCategory.IsRibbonEquivalent ℂ r.θ (s.translate x hx).θ := by
  simp only [haveSameModularData_iff_translate hr hs,equivalent_iff_modularDataEquiv hr hc]

/-- Even without positivity or a distinguished vacuum the matrices
determine the braided equivalence class in low rank. -/
theorem TensorCategory.HaveSameModularData.braided_of_rank_le_five
    (h : TensorCategory.HaveSameModularData ℂ r.θ s.θ)
    (hr : r.IsModular ℂ) (hs : s.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 5) :
    Nonempty (LinearBraidedEquivalence ℂ C D) := by
  obtain ⟨_,_,_,⟨e⟩⟩ := (haveSameModularData_iff_translate hr hs).mp h
  obtain ⟨E,_,_⟩ := e.lifts_of_rank_le_five hr hc
  exact ⟨E⟩

/-- The positivity assumptions in the unmarked criterion can instead
be replaced by a condition on the invertible objects of one side. -/
theorem RibbonStructure.equivalent_iff_same_data_of_unique_unit
    (hr : r.IsModular ℂ) (hs : s.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 5)
    (hu : ∀ x : SimpleClass D, Nonempty (x.rep ⊗ x.rep ≅ 𝟙_ D) →
      twistScalar ℂ s x = 1 → x = fusionUnitClass ℂ) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔
      TensorCategory.HaveSameModularData ℂ r.θ s.θ := by
  rw [equivalent_iff_modularDataEquiv hr hc]
  constructor
  · rintro ⟨e⟩
    exact e.haveSameModularData
  · rintro ⟨_,_,e,a,t⟩
    have A : ∀ i j, r.sMatrix ℂ i j = s.sMatrix ℂ (e i) (e j) := fun i j => (a i j).symm
    have T : ∀ i, twistScalar ℂ r i = twistScalar ℂ s (e i) := fun i => (t i).symm
    have h := hu (e u) (SMatrixEquiv.vacuum_square hr hs e A)
      ((T u).symm.trans (twistScalar_vacuum_over ℂ r))
    exact ⟨⟨⟨e,h,A⟩,T⟩⟩

/-- The unmarked criterion holds without conditions on ribbon signs
through rank three. Counterexamples occur in ranks four and five. -/
theorem RibbonStructure.equivalent_iff_same_data_of_rank_le_three
    (hr : r.IsModular ℂ) (hs : s.IsModular ℂ) (hc : Nat.card (SimpleClass C) ≤ 3) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔
      TensorCategory.HaveSameModularData ℂ r.θ s.θ :=
  (equivalent_iff_modularDataEquiv hr (hc.trans (by decide))).trans
    (haveSameModularData_iff_of_rank_le_three hr hs hc).symm

end CatLib
