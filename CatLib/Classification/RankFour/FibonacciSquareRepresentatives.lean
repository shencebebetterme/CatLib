/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:59:19 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareClasses
public import CatLib.Classification.RankTwo.FibonacciRepresentatives

/-! # Explicit representatives for the square of the Fibonacci rule

Each tensor category is a product of two of the Fibonacci and Yang–Lee
categories. In a braided or ribbon representative each factor also
specifies the orientation of the braiding. Only the order of the two
factors is immaterial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Square
open CategoryTheory RankFour
attribute [local instance] Abelian.hasFiniteBiproducts classFintype
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- Choose either ordering for constructing the Deligne product. -/
def pairModel {I : Type*} (F : I → Fibonacci.RibbonModel) (p : Sym2 I) : RibbonModel :=
  product (F (Quot.out p).1) (F (Quot.out p).2)

abbrev basic (p : Sym2 Bool) := pairModel basicModel p
abbrev oriented (p : Sym2 (Bool × Bool)) := pairModel (Function.uncurry orientedModel) p

private theorem unique_pair {I J : Type*} (e : I ≃ J) (q : Sym2 J) :
    ∃! p, q = Sym2.map e p := by
  refine ⟨q.map e.symm,?_,fun p h => Sym2.map.injective e.injective ?_⟩
  · induction q using Sym2.inductionOn with
    | _ x y => simp
  · rw [← h]
    induction q using Sym2.inductionOn with
    | _ x y => simp

def formEquiv : Bool ≃ Dimension :=
  Fibonacci.tensorRepresentatives.trans Fibonacci.tensor_classification.classesEquiv

def orientationEquiv : Bool × Bool ≃ Twist :=
  Fibonacci.braidedRepresentatives.trans Fibonacci.braided_classification.classesEquiv

theorem basic_dimension (p : Sym2 Bool) :
    tensorInvariant (basic p).toRealization = p.map formEquiv :=
  (product_dimensions _ _).trans (congrArg (Sym2.map formEquiv) (Quot.out_eq p))

theorem oriented_twists (p : Sym2 (Bool × Bool)) :
    ribbonInvariant (oriented p) = p.map orientationEquiv := by
  have e (i : Bool × Bool) : rankTwoTwist (orientedModel i.1 i.2) = orientationEquiv i :=
    Subtype.ext (Fibonacci.braidedInvariant_forget _).symm
  exact (product_twists _ _).trans ((congrArg₂ Sym2.mk (e (Quot.out p).1) (e (Quot.out p).2)).trans
    (congrArg (Sym2.map orientationEquiv) (Quot.out_eq p)))

variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    (h : Model.fibonacciSquared.Represents C)
include h

/-- Tensor classification of any category with this based Grothendieck ring. -/
theorem unique_tensor_form :
    ∃! p : Sym2 Bool, TensorCategory.IsTensorEquivalent ℂ C (basic p).C := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨P⟩ := SquareFactors.of_model h
  have e (p) : TensorCategory.IsTensorEquivalent ℂ C (basic p).C ↔ P.dimensions = p.map formEquiv := by
    rw [← basic_dimension]
    exact P.tensor_iff (factors _)
  simpa only [e] using unique_pair formEquiv P.dimensions

variable [BraidedCategory C]

theorem unique_ribbon_form (r : RibbonStructure C) :
    ∃! p : Sym2 (Bool × Bool), TensorCategory.IsRibbonEquivalent ℂ r.θ (oriented p).ribbon.θ := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨P⟩ := SquareFactors.of_model h
  have e (p) : TensorCategory.IsRibbonEquivalent ℂ r.θ (oriented p).ribbon.θ ↔
      P.twists r = p.map orientationEquiv := by
    rw [← oriented_twists]
    exact P.ribbon_iff (factors _) r _
  simpa only [e] using unique_pair orientationEquiv (P.twists r)

/-- No initial twist or spherical structure need be supplied. -/
theorem unique_braided_form :
    ∃! p : Sym2 (Bool × Bool), TensorCategory.IsBraidedEquivalent ℂ C (oriented p).C := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨P⟩ := SquareFactors.of_model h
  obtain ⟨r⟩ := P.ribbon
  let := P.uniquePivot
  simpa only [RibbonStructure.ribbon_iff_braided_of_unique_pivot] using unique_ribbon_form h r

end CatLib.Fibonacci.Square
