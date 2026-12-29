/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:35:52 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointDimensions
public import CatLib.FusionCategory.Grothendieck.TowerMultiplicity

/-! # Recovering all five labels from the sixth tensor power

The multiplicity vector has exactly one collision, between the tensor unit
and label 3. Tensor equivalences preserve the unit, resolving this collision.
-/

@[expose] public section
namespace CatLib.AdjointThreeFour
open CategoryTheory TensorLink

/-- The six-step right fusion counts, in the fixed order of the rule. -/
theorem sixth_counts : rule.powerMultiplicity 0 3 6 = ![5,16,9,5,10] := by
  apply funext
  decide +kernel

/-- All non-unit labels can be recognized from the sixth power. -/
theorem sixth_separates : rule.PowerSeparates 0 3 6 := by
  unfold FusionTable.PowerSeparates
  rw [sixth_counts]
  decide +kernel

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}

/-- The multiplicities in any categorification, without a braiding. -/
theorem sixth_multiplicity (h : categoryTable ℂ e = rule) (i : Fin 5) :
    Module.finrank ℂ ((e i).rep ⟶ tower (e 3).rep 6) = ![5,16,9,5,10] i := by
  rw [tower_multiplicity h (RankFive.table_laws .adjointSU3Level4),sixth_counts]

/-- A tensor equivalence matching the sixth powers respects every label. -/
theorem labels_of_sixth (h : categoryTable ℂ e = rule) (h' : categoryTable ℂ f = rule)
    (F : C ≌ D) (lin : F.functor.Linear ℂ) (mon : Nonempty F.functor.Monoidal)
    (six : F.functor.obj (tower (e 3).rep 6) ≅ tower (f 3).rep 6)
    (i : Fin 5) : SimpleClass.equivOfEquivalence F (e i) = f i :=
  labels_of_tower h h' (RankFive.table_laws .adjointSU3Level4) sixth_separates F lin mon six i

end CatLib.AdjointThreeFour
