/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:37:07 +08:00
-/
import CatLib.FusionCategory.Witt.PropertySField
import CatLib.FusionCategory.Witt.FieldRules
import CatLib.FusionCategory.SuperWitt.FieldComparison

/-! # A single comparison preserves fusion rules, ribbons and Witt generators -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionCenter CatLib.Witt CatLib.Witt.PropertySProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example {l : Type*} [Field l] [IsAlgClosed l] {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D]
    (r : CommonBraidedForm k l C D) (s : RibbonStructure C) (i : SimpleClass C) :
    ∃ z : r.K, r.left.field z = twistScalar k s i ∧
      r.right.field z = twistScalar l (r.ribbonEquiv s) (r.labels i) :=
  r.ribbonEquiv_spec s i

example (X : Model k) :
    FusionTable.Relabels (categoryRule k X.C) (categoryRule ℂ X.complexRepresentative.C) ∧
    Nonempty (RibbonStructure X.C ≃ RibbonStructure X.complexRepresentative.C) ∧
    (X.PropertyS ↔ X.complexRepresentative.PropertyS) :=
  ⟨X.complexRepresentative_rule,⟨X.complexRepresentativeRibbons⟩,
    X.complexRepresentative_propertyS.symm⟩

example (Y : Model ℂ) :
    SuperWitt.fieldComparison k (SuperWitt.baseChange k (classOf (Y.overField k))) =
      SuperWitt.baseChange ℂ (classOf Y) := by
  rw [SuperWitt.fieldComparison_baseChange,Model.overField_class]

example {n : ℕ} (t : FusionTable n) :
    Nonempty ((ruleSubgroup ℂ t).map (SuperWitt.baseChange ℂ) ≃+
      (ruleSubgroup k t).map (SuperWitt.baseChange k)) :=
  ⟨SuperWitt.comparisonSubgroup k (fieldComparison_ruleSubgroup k t)⟩

example (i : Index k) : modulus (indexComparison k i) = modulus i ∧
    (AddSubgroup.zmultiples (classOf (generator i))).map (fieldComparison k).toAddMonoidHom =
      AddSubgroup.zmultiples (classOf (generator (indexComparison k i))) :=
  ⟨modulus_indexComparison i,cycle_indexComparison i⟩

#print axioms CatLib.CommonBraidedForm.ribbonEquiv
#print axioms CatLib.Witt.ClassifiesRule.overField
#print axioms CatLib.Witt.fieldComparison_propertyS
#print axioms CatLib.SuperWitt.fieldComparison
