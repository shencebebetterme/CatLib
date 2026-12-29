/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:23:56 +08:00
-/
module

public import CatLib.Classification.Modular.SuperWittLabels

/-! # Super-Witt classification of low-rank modular categories

Both ranges, ranks one through five and ranks two through five, give
fifty super-Witt classes. There are six finite-order classes. Equality
is decided by the projection of the ordinary generator expression.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory LowRankModular SuperWitt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace RibbonStructure.IsModular
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5)

def superLabel : SuperLabel := (generatorEquiv (m.wittLabel hi)).project

@[simp] theorem superLabel_value :
    (m.superLabel hi).value = baseChange ℂ m.wittClass := by
  rw [superLabel,SuperLabel.project_value,generatorEquiv_value,wittLabel_value]

theorem superLabel_eq_iff {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {s : RibbonStructure D} (n : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) ≤ 5) :
    m.superLabel hi = n.superLabel hd ↔ baseChange ℂ m.wittClass = baseChange ℂ n.wittClass := by
  rw [← SuperLabel.value_injective.eq_iff,superLabel_value,superLabel_value]

end RibbonStructure.IsModular

namespace LowRankModular
namespace WittModels
variable {l : ℕ}

abbrev superWitt (X : WittModels l) : SuperWittGroup ℂ := baseChange ℂ X.witt

def superIndex (X : WittModels l) : SuperLabel := (generatorEquiv X.index).project

@[simp] theorem superIndex_value (X : WittModels l) : X.superIndex.value = X.superWitt := by
  rw [superIndex,SuperLabel.project_value,generatorEquiv_value,value_index]

theorem superRealize (lo : l ≤ 2) (i : SuperLabel) :
    ∃ X : WittModels l, X.superWitt = i.value := by
  obtain ⟨a,e⟩ := generatorEquiv.surjective i.lift
  obtain ⟨X,h⟩ := realize lo a
  exact ⟨X,congrArg (baseChange ℂ) (h.trans ((generatorEquiv_value a).symm.trans
    (congrArg GeneratorLabel.value e)))⟩

def superSetoid (l : ℕ) : Setoid (WittModels l) := Setoid.ker superWitt

theorem superClassification (lo : l ≤ 2) :
    ClassifiedBy (superSetoid l) superIndex (fun _ => True) :=
  ClassifiedBy.ofValues SuperLabel.value_injective superIndex_value (superRealize lo)

def superClassesEquiv (lo : l ≤ 2) : Quotient (superSetoid l) ≃ SuperLabel :=
  (superClassification lo).labelsEquiv

theorem card_superClasses (lo : l ≤ 2) : Nat.card (Quotient (superSetoid l)) = 50 :=
  (Nat.card_congr (superClassesEquiv lo)).trans SuperLabel.card

theorem card_superImage (lo : l ≤ 2) : Nat.card (Set.range (superWitt (l:=l))) = 50 :=
  (Nat.card_congr (Setoid.quotientKerEquivRange superWitt).symm).trans (card_superClasses lo)

end WittModels

namespace SuperLabel

theorem finite_iff (i : SuperLabel) :
    IsOfFinAddOrder i.value ↔ ∃ a, i = Sum.inl a := by
  rw [value,baseChange_torsion_iff,GeneratorLabel.finite_iff]
  rcases i with a|(b|c) <;> simp [lift]

theorem order_counts :
    Nat.card {i : SuperLabel // IsOfFinAddOrder i.value} = 6 ∧
    Nat.card {i : SuperLabel // ¬ IsOfFinAddOrder i.value} = 44 := by
  classical
  let := freeIndex_finite
  let f (a : SuperFiniteLabel) : {i : SuperLabel // IsOfFinAddOrder i.value} :=
    ⟨.inl a,(finite_iff _).mpr ⟨a,rfl⟩⟩
  have h : Function.Bijective f := by
    refine ⟨fun a b e => Sum.inl.inj (congrArg Subtype.val e),?_⟩
    intro i
    obtain ⟨a,t⟩ := (finite_iff _).mp i.property
    exact ⟨a,Subtype.ext t.symm⟩
  have t := (Nat.card_congr (Equiv.ofBijective f h)).symm.trans
    (by rw [Nat.card_eq_fintype_card];decide : Nat.card SuperFiniteLabel = 6)
  have e := Nat.card_congr (Equiv.sumCompl (fun i : SuperLabel => IsOfFinAddOrder i.value))
  rw [Nat.card_sum,t,card] at e
  exact ⟨t,by omega⟩

end SuperLabel
end LowRankModular
end CatLib
