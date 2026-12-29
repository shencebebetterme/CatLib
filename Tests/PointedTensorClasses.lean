/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:27 +08:00
-/
module

public import CatLib.Classification.Pointed.TensorClasses

/-! # Pointed fusion categories and their underlying third cohomology -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.TensorCategory CatLib.LowRankPointed
set_option backward.isDefEq.respectTransparency false

universe u v
example {C : Type u} [Category.{v} C] [PointedFusionCategory ℂ C]
    (h : Nat.card (SimpleClass C) = 4) :
    ∃! a : TensorLabel, IsTensorEquivalent ℂ a.Model C :=
  tensor_classification C (by omega) (by omega)

example (P : FusionTable.Realization.{u,v,0} ℂ PrimeModularRule.kleinFour.entry.laws) :
    ∃! i : Fin 4, IsTensorEquivalent ℂ (TensorLabel.Model ⟨.kleinFour,i⟩) P.C :=
  Shape.kleinFour.tensor_realization P

example : Nat.card (Quotient (tensorSetoid 4)) = 8 :=
  exact_tensor_counts.2.2.1

example : Nat.card (Quotient (FusionTable.Realization.tensorSetoid.{1,0,0} ℂ
    PrimeModularRule.cyclicFive.entry.laws)) = 3 :=
  Shape.cyclicFive.tensor_card

example (i j : Fin 4) :
    ¬ IsTensorEquivalent ℂ (TensorLabel.Model ⟨.cyclicFour,i⟩)
      (TensorLabel.Model ⟨.kleinFour,j⟩) := by
  rw [TensorLabel.tensor_iff_eq]
  intro h
  cases h

example (a b : ZMod 5) (e : Cyclic 5 ≃* Cyclic 5) :
    (Cyclic.law a).cohomologyClass =
      ((Cyclic.law b).comap e.toMonoidHom).cohomologyClass ↔
    a = ((e (Cyclic.gen 5)).toAdd.val * (e (Cyclic.gen 5)).toAdd.val) • b :=
  Shape.cyclicFive.pull_iff a b e

#print axioms CatLib.LowRankPointed.Klein.existsUnique
#print axioms CatLib.LowRankPointed.Cyclic.existsUnique
#print axioms CatLib.LowRankPointed.tensor_classification
#print axioms CatLib.LowRankPointed.exact_tensor_counts
#print axioms CatLib.LowRankPointed.Shape.tensor_card
