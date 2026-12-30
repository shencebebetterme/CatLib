/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:08:54 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Quotient
public import CatLib.Classification.RankFive.Izumi.Reflection
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Recovering a reflection of an Izumi–Xu category from the fusion ring

The input is an unbraided complex fusion category, with no pivotal,
spherical, positivity or equivariantization hypothesis.
-/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v

theorem tensor_reduction {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table Model.izumiEquivariantization) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D)
      (f : Fin 4 ≃ SimpleClass D),
      categoryTable ℂ f = RankFour.Model.nearGroupC3Six.table ∧
      (∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) ∧
      IsTensorEquivalent ℂ C (EquivariantObject Two D) := by
  obtain ⟨D,cat,fus,actG,tens,E,mon,add,lin,ker⟩ := tensor_descent h
  obtain ⟨f,hf⟩ := quotient_table h E ker
  have five : Nat.card (SimpleClass (EquivariantObject Two D)) = 5 :=
    (Nat.card_congr (e.trans (SimpleClass.equivOfEquivalence E))).symm.trans (Nat.card_fin _)
  exact ⟨D,cat,fus,actG,tens,f,hf,acts_by_dual hf five,
    E.functor,mon,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

end CatLib.RankFive.Izumi
