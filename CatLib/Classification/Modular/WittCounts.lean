/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:37:55 +08:00
-/
module

public import CatLib.Classification.Modular.WittLabels

/-! # Seventy distinct Witt classes in ranks two through five

The quotient concerns actual complex modular categories. The invariant
uses braided classes of minimal representatives and distinguishes a
Witt class from its inverse unless they agree in the group. Allowing
rank one leaves the answer unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory ModularRankModel LowRankModular
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace RibbonStructure.IsModular
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5)

include hi in
theorem exists_wittLabel : ∃ i, WittLabel.value i = m.wittClass := by
  by_cases lo : 2 ≤ Nat.card (SimpleClass C)
  · rw [← BraidedClasses.witt_braidedClassOf m rfl]
    exact WittLabel.of_class lo hi _
  have pos : 0 < Nat.card (SimpleClass C) := by
    let := SimpleClass.fintype ℂ C
    exact Nat.card_pos_iff.mpr ⟨⟨fusionUnitClass ℂ⟩,inferInstance⟩
  exact ⟨.inl (),(m.wittClass_eq_zero_of_rank_one (by omega)).symm⟩

/-- The oriented class, independent of a numbering or a choice of algebra. -/
def wittLabel : WittLabel := (m.exists_wittLabel hi).choose

@[simp] theorem wittLabel_value : (m.wittLabel hi).value = m.wittClass :=
  (m.exists_wittLabel hi).choose_spec

theorem wittLabel_eq_iff {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {s : RibbonStructure D} (n : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) ≤ 5) :
    m.wittLabel hi = n.wittLabel hd ↔ m.wittClass = n.wittClass := by
  rw [← WittLabel.value_injective.eq_iff, wittLabel_value, wittLabel_value]

end RibbonStructure.IsModular

namespace LowRankModular

/-- The lower bound will be one or two. The upper bound is five. -/
abbrev WittModels (l : ℕ) := Σ n : Set.Icc l 5, ModularRankModel.{1} n.val

namespace WittModels
variable {l : ℕ}

abbrev witt (X : WittModels l) : WittGroup ℂ := X.2.wittClass

def index (X : WittModels l) : WittLabel :=
  RibbonStructure.IsModular.wittLabel (r := X.2.twist) X.2.modular.modular
    (X.2.rank_eq.le.trans X.1.property.2)

@[simp] theorem value_index (X : WittModels l) : X.index.value = X.witt :=
  RibbonStructure.IsModular.wittLabel_value _ _

theorem realize_class {n : ℕ} (lo : l ≤ n) (hi : n ≤ 5) (q : BraidedClasses.{1} n) :
    ∃ X : WittModels l, X.witt = q.witt := by
  refine Quotient.inductionOn q ?_
  intro P
  exact ⟨⟨⟨n,lo,hi⟩,P⟩,rfl⟩

/-- The vacuum already has a rank-four representative. -/
theorem realize (lo : l ≤ 2) (i : WittLabel) : ∃ X : WittModels l, X.witt = i.value := by
  rcases i with ⟨⟩|⟨j,x⟩
  · obtain ⟨X,e⟩ := realize_class (show l ≤ 4 by omega) (by decide) (Four.pointed false).val
    exact ⟨X,e.trans (Four.witt _)⟩
  exact realize_class (n := j.val+2) (by omega) (by omega) x.val

/-- Equality is tested in the Witt group of actual categories. -/
def wittSetoid (l : ℕ) : Setoid (WittModels l) := Setoid.ker witt

theorem classification (lo : l ≤ 2) :
    ClassifiedBy (wittSetoid l) index (fun _ => True) where
  exists_iff i := by
    obtain ⟨X,h⟩ := realize lo i
    exact iff_of_true trivial ⟨X,WittLabel.value_injective (X.value_index.trans h)⟩
  equiv_iff X Y := by
    change X.witt = Y.witt ↔ _
    rw [← WittLabel.value_injective.eq_iff,value_index,value_index]

def classesEquiv (lo : l ≤ 2) : Quotient (wittSetoid l) ≃ WittLabel :=
  (classification lo).labelsEquiv

theorem card_classes (lo : l ≤ 2) : Nat.card (Quotient (wittSetoid l)) = 70 :=
  (Nat.card_congr (classesEquiv lo)).trans WittLabel.card

/-- Count the actual subset of the Witt group as well as the quotient. -/
theorem card_image (lo : l ≤ 2) :
    Nat.card (Set.range (witt (l := l))) = 70 :=
  (Nat.card_congr (Setoid.quotientKerEquivRange witt).symm).trans (card_classes lo)

end WittModels

theorem witt_counts :
    Nat.card (Quotient (WittModels.wittSetoid 2)) = 70 ∧
    Nat.card (Quotient (WittModels.wittSetoid 1)) = 70 :=
  ⟨WittModels.card_classes le_rfl,WittModels.card_classes (by decide)⟩

end LowRankModular
end CatLib
