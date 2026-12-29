/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:02:44 +08:00
-/
module

public import CatLib.Classification.Modular.WittFieldRanks

/-! # Small-rank Witt classification in characteristic zero

Each of the seventy ordinary and fifty super-Witt labels has a
representative over the given field. Equality of labels classifies
actual nondegenerate categories without a choice of ribbon or of
numbering. The identification of the label sets uses the same
comparison of scalars at every rank and for both groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

def GeneratorLabel.valueOver (i : GeneratorLabel) : WittGroup k := (fieldComparison k).symm i.value

def SuperLabel.valueOver (i : SuperLabel) : SuperWittGroup k :=
  (SuperWitt.fieldComparison k).symm i.value

theorem GeneratorLabel.valueOver_injective : Function.Injective (valueOver k) :=
  (fieldComparison k).symm.injective.comp value_injective

theorem SuperLabel.valueOver_injective : Function.Injective (valueOver k) :=
  (SuperWitt.fieldComparison k).symm.injective.comp value_injective

@[simp] theorem GeneratorLabel.map_valueOver (i : GeneratorLabel) :
    fieldComparison k (i.valueOver k) = i.value :=
  (fieldComparison k).apply_symm_apply _

@[simp] theorem SuperLabel.map_valueOver (i : SuperLabel) :
    SuperWitt.fieldComparison k (i.valueOver k) = i.value :=
  (SuperWitt.fieldComparison k).apply_symm_apply _

theorem SuperLabel.project_valueOver (i : GeneratorLabel) :
    i.project.valueOver k = SuperWitt.baseChange k (i.valueOver k) := by
  apply (SuperWitt.fieldComparison k).injective
  rw [map_valueOver,project_value,SuperWitt.fieldComparison_baseChange,GeneratorLabel.map_valueOver]

theorem GeneratorLabel.mem_over_iff (i : GeneratorLabel) {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    i.valueOver k ∈ wittAtOver k n ↔ i.Occurs n := by
  rw [← fieldComparison_wittAt,map_valueOver,mem_iff _ lo hi]

theorem SuperLabel.mem_over_iff (i : SuperLabel) {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    i.valueOver k ∈ superWittAtOver k n ↔ i.Occurs n := by
  rw [← fieldComparison_superWittAt,map_valueOver,mem_iff lo hi]

theorem GeneratorLabel.order_over (i : GeneratorLabel) :
    addOrderOf (i.valueOver k) = Sum.elim FiniteLabel.order (fun _ => 0) i := by
  rw [← (fieldComparison k).addOrderOf_eq,map_valueOver,order_eq]

theorem SuperLabel.finite_over_iff (i : SuperLabel) :
    IsOfFinAddOrder (i.valueOver k) ↔ ∃ a : SuperFiniteLabel, i = Sum.inl a := by
  rw [← addOrderOf_pos_iff,← (SuperWitt.fieldComparison k).addOrderOf_eq,map_valueOver,
    addOrderOf_pos_iff,finite_iff]

variable {k}

theorem unique_generator_over (X : NondegenerateBraidedFusion k)
    (hi : Nat.card (SimpleClass X.C) ≤ 5) : ∃! i : GeneratorLabel, i.valueOver k = X.wittClass := by
  obtain ⟨Y,⟨E⟩⟩ := X.exists_wittModel
  let M := Y.complexRepresentative
  have a : Nat.card (SimpleClass M.C) ≤ 5 := Y.complexRepresentative_rank.le.trans
    ((Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).le.trans hi)
  obtain ⟨r⟩ := ribbon_of_rank_le_five (C:=M.C) a
  obtain ⟨i,p,_⟩ := unique_generator (r.isModular_of_isMugerNondegenerate ℂ M.nd) a
  have e : i.valueOver k = X.wittClass := by
    apply (fieldComparison k).injective
    rw [GeneratorLabel.map_valueOver,X.wittClass_eq (M:=Y) E,← Y.complexRepresentative_class]
    exact p.trans (NondegenerateBraidedFusion.wittClass_model M)
  exact ⟨i,e,fun j b => GeneratorLabel.valueOver_injective k (b.trans e.symm)⟩

/-- Even the lower rank bound can be imposed without choosing a ribbon. -/
abbrev WittModelsOver (k : Type*) [Field k] (l : ℕ) :=
  {X : Model k // Nat.card (SimpleClass X.C) ∈ Set.Icc l 5}

namespace WittModelsOver
variable {l : ℕ}

abbrev witt (X : WittModelsOver k l) : WittGroup k := classOf X.val

abbrev superWitt (X : WittModelsOver k l) : SuperWittGroup k := SuperWitt.baseChange k X.witt

def index (X : WittModelsOver k l) : GeneratorLabel :=
  (unique_generator_over X.val X.property.2).choose

def superIndex (X : WittModelsOver k l) : SuperLabel := X.index.project

@[simp] theorem index_value (X : WittModelsOver k l) : X.index.valueOver k = X.witt :=
  (unique_generator_over X.val X.property.2).choose_spec.1.trans
    (NondegenerateBraidedFusion.wittClass_model X.val)

@[simp] theorem superIndex_value (X : WittModelsOver k l) :
    X.superIndex.valueOver k = X.superWitt := by
  rw [superIndex,SuperLabel.project_valueOver,index_value]

variable (k)

theorem realize (lo : l ≤ 2) (i : GeneratorLabel) :
    ∃ X : WittModelsOver k l, X.witt = i.valueOver k := by
  obtain ⟨P,h⟩ := i.realize
  have a : i.valueOver k ∈ wittAtOver k P.1.val := by
    rw [← fieldComparison_wittAt,GeneratorLabel.map_valueOver]
    exact mem_wittAt_iff.mpr ⟨P.2,h⟩
  obtain ⟨M,e,r⟩ := (mem_wittAtOver_iff k P.1.property.2).mp a
  exact ⟨⟨M,by rw [r];exact ⟨lo.trans P.1.property.1,P.1.property.2⟩⟩,e⟩

theorem super_realize (lo : l ≤ 2) (i : SuperLabel) :
    ∃ X : WittModelsOver k l, X.superWitt = i.valueOver k := by
  obtain ⟨M,e⟩ := realize k lo i.lift
  exact ⟨M,by rw [superWitt,e,← SuperLabel.project_valueOver,SuperLabel.project_lift]⟩

theorem classification (lo : l ≤ 2) :
    ClassifiedBy (Setoid.ker (witt (k:=k) (l:=l))) index (fun _ => True) :=
  ClassifiedBy.ofValues (GeneratorLabel.valueOver_injective k) index_value (realize k lo)

theorem superClassification (lo : l ≤ 2) :
    ClassifiedBy (Setoid.ker (superWitt (k:=k) (l:=l))) superIndex (fun _ => True) :=
  ClassifiedBy.ofValues (SuperLabel.valueOver_injective k) superIndex_value (super_realize k lo)

theorem card_classes (lo : l ≤ 2) :
    Nat.card (Quotient (Setoid.ker (witt (k:=k) (l:=l)))) = 70 ∧
    Nat.card (Quotient (Setoid.ker (superWitt (k:=k) (l:=l)))) = 50 :=
  ⟨(Nat.card_congr (classification k lo).labelsEquiv).trans GeneratorLabel.card,
    (Nat.card_congr (superClassification k lo).labelsEquiv).trans SuperLabel.card⟩

end WittModelsOver
end CatLib.LowRankModular
