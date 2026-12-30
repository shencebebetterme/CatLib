/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:40:33 +08:00
-/
import CatLib.Modular.WZW.TiltingSpecialization
import CatLib.Models.WZW.TiltingQuotient

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
open DynkinType.LongestAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)

example : orderOf ((t.q k : ℂ) ^ 2) = t.lacing * (k + t.dualCoxeter) := t.orderOf_q_sq k
example : ModularTensorCategory ℂ (AlcoveQuotient t k) := inferInstance
example : ModularTensorCategory ℂ (AlcoveQuotient .E₈ 0) := alcoveQuotient_modular .E₈ 0
example : (alcoveComparison t k).IsEquivalence := inferInstance
example : (alcoveComparison t k).Braided := inferInstance
example : (alcoveComparison t k).Linear ℂ := inferInstance
example : Weight t k ≃ SimpleClass (AlcoveQuotient t k) := alcoveQuotientLabels t k
example (a : Weight t k) : Simple (alcoveSimple a) := inferInstance
example (a : Weight t k) :
    (alcoveComparison t k).obj (alcoveSimple a) = (quantumModel t k).line a :=
  alcoveComparison_line t k a

example (X Y : (t.longestAction k).AlcoveTensors) :
    (β_ X Y).hom.hom.hom.hom =
      ((t.longestAction k).crossing X.obj.obj.obj Y.obj.obj.obj).hom := rfl

example (X : (t.longestAction k).AlcoveTensors) (d : Indecomposable X)
    (z : ℂ) (hz : orderOf (z ^ 2) = t.lacing * (k + t.dualCoxeter)) :
    DynkinType.pivotCharacter X.obj.obj.obj z ≠ 0 ↔ DynkinType.LevelBound X.obj.obj.obj :=
  alcoveTensor_pivotCharacter_ne_zero_iff ((alcoveTensor_indecomposable_iff _ X).mp d) hz

example (X : (t.longestAction k).AlcoveTensors) (d : Indecomposable X.obj.obj.obj) :
    NegligibleMorphism (t.longestAction k).alcoveRibbon (𝟙 X) ↔
      ¬ DynkinType.LevelBound X.obj.obj.obj :=
  (negligibleObject_iff_id _ _).symm.trans (alcoveTensor_negligible_iff d)

example (a : Fin t.rank → ℕ) (ha : ∀ i, t.comark i ≤ k) (h : k < t.level a) :
    ∃ X : (t.longestAction k).AlcoveTensors, Indecomposable X.obj.obj.obj ∧
      DynkinType.ProbeTop X.obj.obj.obj (fun i => (a i : ℤ)) ∧
      NegligibleObject (t.longestAction k).alcoveRibbon X := by
  obtain ⟨X,d,p,_,_,e⟩ := (t.longestAction k).exists_indecomposable_top a (fun i _ => ha i)
  exact ⟨X,d,p,(alcoveTensor_negligible_iff d).mpr (fun b =>
    h.not_ge (e.mp ((alcoveTensor_dim_ne_zero_iff d).mpr b)))⟩

#print axioms FullRibbonSubcategory.quotientInclusion
#print axioms alcoveTensor_dim_ne_zero_iff_level
#print axioms alcoveTensor_negligible_iff
#print axioms alcoveTensor_indecomposable_iff
#print axioms exists_indecomposable_top
#print axioms exists_indecomposable_at_order
#print axioms alcoveComparison_equivalence
#print axioms alcoveComparison_twist
#print axioms alcoveQuotient_modular
#print axioms alcoveSimpleIso
