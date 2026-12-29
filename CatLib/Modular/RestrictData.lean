/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:58:23 +08:00
-/
module

public import CatLib.Modular.DataLift
public import CatLib.Modular.Transitive.Factors
public import CatLib.FusionCategory.Deligne.BraidedFactorization

/-! # Restricting a modular-data equivalence

The fusion-rule bijection recovered from S identifies simple labels in
corresponding full subcategories. Restricting the prescribed permutation
still preserves the vacuum, S and twists, also for the two centralizers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section Rules
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

theorem FusionRulesEquiv.restrict_labels (e : FusionRulesEquiv k C D)
    (P : ClosedSimpleClasses k C) (Q : ClosedSimpleClasses k D) (h : P = e.pull Q)
    (i : SimpleClass P.Category) :
    (Q.simpleEquiv ((e.restrict P Q h).labels i)).val = e.labels (P.simpleEquiv i).val := by
  subst P
  simp [FusionRulesEquiv.restrict]

end Rules

namespace ModularDataEquiv
attribute [local instance] ExactFactorization.subBraided
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {r : RibbonStructure C} {s : RibbonStructure D} (e : ModularDataEquiv ℂ r s)
    (hm : r.IsModular ℂ)
    (P : ClosedSimpleClasses ℂ C) (Q : ClosedSimpleClasses ℂ D)

/-- Restriction to a matched pair of fusion subcategories. -/
def restrict (h : P = (e.rules hm).pull Q) :
    ModularDataEquiv ℂ (P.restrictRibbon r) (Q.restrictRibbon s) where
  labels := ((e.rules hm).restrict P Q h).labels
  unit := ((e.rules hm).restrict P Q h).unit
  entry i j := by
    rw [P.restrictRibbon_sMatrix,Q.restrictRibbon_sMatrix,e.entry,
      (e.rules hm).restrict_labels P Q h,(e.rules hm).restrict_labels P Q h]
    rfl
  twist i := by
    rw [← Transitive.factor_twist,← Transitive.factor_twist,e.twist,
      (e.rules hm).restrict_labels P Q h]
    rfl

theorem restrict_labels (h : P = (e.rules hm).pull Q) (i : SimpleClass P.Category) :
    (Q.simpleEquiv ((e.restrict hm P Q h).labels i)).val = e.labels (P.simpleEquiv i).val :=
  (e.rules hm).restrict_labels P Q h i

theorem centralizer_eq (h : P = (e.rules hm).pull Q) :
    P.centralizer = (e.rules hm).pull Q.centralizer := by
  rw [h,e.centralizer hm Q]

end ModularDataEquiv
end CatLib
