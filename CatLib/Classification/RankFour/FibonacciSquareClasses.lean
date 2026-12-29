/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:43:11 +08:00
-/
module

public import CatLib.Classification.ModelClasses
public import CatLib.Classification.RankFour.FibonacciSquareModels
public import Mathlib.Data.Sym.NatCard

/-! # Equivalence classes of the square of the Fibonacci rule

Tensor classes are unordered pairs of the two tensor forms. Braided and
ribbon classes are unordered pairs of the four primitive fifth roots.
The quotient relations allow arbitrary linear equivalences preserving
the indicated structures, without requiring a fixed matching of labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Square
open CategoryTheory FusionTable RankFour
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts classFintype
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

local notation "h₄" => Model.fibonacciSquared.table_laws
abbrev tensorRel : Setoid TensorModel := Realization.tensorSetoid ℂ _
abbrev braidedRel : Setoid BraidedModel := BraidedRealization.braidedSetoid ℂ _
abbrev ribbonRel : Setoid RibbonModel := RibbonRealization.ribbonSetoid ℂ _

theorem realize_dimensions (d : Sym2 Dimension) :
    ∃ A B : Fibonacci.RibbonModel, tensorInvariant (product A B).toRealization = d := by
  induction d using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨σ,a⟩ := (model_dimension_iff x.val).mp x.property
    obtain ⟨τ,b⟩ := (model_dimension_iff y.val).mp y.property
    exact ⟨model σ,model τ,(product_dimensions _ _).trans
      (congrArg₂ Sym2.mk (Subtype.ext a) (Subtype.ext b))⟩

theorem realize_twists (t : Sym2 Twist) :
    ∃ A B : Fibonacci.RibbonModel, ribbonInvariant (product A B) = t := by
  induction t using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨A,a⟩ := (Fibonacci.ribbon_classification.exists_iff x.val).mp x.property
    obtain ⟨B,b⟩ := (Fibonacci.ribbon_classification.exists_iff y.val).mp y.property
    exact ⟨A,B,(product_twists _ _).trans (congrArg₂ Sym2.mk (Subtype.ext a) (Subtype.ext b))⟩

theorem tensor_classification :
    ClassifiedBy tensorRel tensorInvariant (fun _ => True) where
  exists_iff d := by
    obtain ⟨A,B,e⟩ := realize_dimensions d
    exact iff_of_true trivial ⟨(product A B).toRealization,e⟩
  equiv_iff M N := (Realization.tensorSetoid_iff M N).trans ((factors M).tensor_iff (factors N))

theorem ribbon_classification :
    ClassifiedBy ribbonRel ribbonInvariant (fun _ => True) where
  exists_iff t := by
    obtain ⟨A,B,e⟩ := realize_twists t
    exact iff_of_true trivial ⟨product A B,e⟩
  equiv_iff M N := (RibbonRealization.ribbonSetoid_iff M N).trans
    ((factors M.toRealization).ribbon_iff (factors N.toRealization) M.ribbon N.ribbon)

theorem braided_classification :
    ClassifiedBy braidedRel braidedInvariant (fun _ => True) where
  exists_iff t := by
    obtain ⟨A,B,e⟩ := realize_twists t
    exact iff_of_true trivial ⟨(product A B).toBraidedRealization,(braidedInvariant_forget _).trans e⟩
  equiv_iff M N := (BraidedRealization.braidedSetoid_iff M N).trans
    ((factors M.toRealization).braided_iff (factors N.toRealization) (canonicalRibbon M) (canonicalRibbon N))

abbrev tensorClasses : Quotient tensorRel ≃ Sym2 Dimension := tensor_classification.labelsEquiv
abbrev braidedClasses : Quotient braidedRel ≃ Sym2 Twist := braided_classification.labelsEquiv
abbrev ribbonClasses : Quotient ribbonRel ≃ Sym2 Twist := ribbon_classification.labelsEquiv

theorem card_dimension : Nat.card Dimension = 2 :=
  (Nat.card_congr Fibonacci.tensor_classification.classesEquiv.symm).trans Fibonacci.card_tensor

theorem card_twist : Nat.card Twist = 4 :=
  (Nat.card_congr Fibonacci.ribbon_classification.classesEquiv.symm).trans Fibonacci.card_ribbon

theorem card_tensor : Nat.card (Quotient tensorRel) = 3 := by
  rw [Nat.card_congr tensorClasses,Sym2.natCard,card_dimension]
  decide

theorem card_braided : Nat.card (Quotient braidedRel) = 10 := by
  rw [Nat.card_congr braidedClasses,Sym2.natCard,card_twist]
  decide

theorem card_ribbon : Nat.card (Quotient ribbonRel) = 10 :=
  (Nat.card_congr (ribbonClasses.trans braidedClasses.symm)).trans card_braided

theorem ribbon_nonempty (M : BraidedRealization.Nondegenerate.{1,0} h₄) :
    Nonempty (RibbonStructure M.val.C) :=
  (factors M.val.toRealization).ribbon

theorem nondegenerate (M : BraidedModel) : IsMugerNondegenerate M.C :=
  (factors M.toRealization).nondegenerate

theorem modular (M : RibbonModel) : M.ribbon.IsModular ℂ :=
  (factors M.toRealization).modular M.ribbon

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} h₄)) = 10 :=
  (Nat.card_congr (BraidedRealization.nondegenerateClassesEquiv h₄ nondegenerate)).trans card_braided

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} h₄)) = 10 :=
  (Nat.card_congr (RibbonRealization.modularClassesEquiv h₄ modular)).trans card_ribbon

end CatLib.Fibonacci.Square
