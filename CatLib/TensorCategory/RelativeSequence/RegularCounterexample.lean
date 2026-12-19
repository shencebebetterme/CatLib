/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:25:25 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.PrintedComparisons
public import CatLib.TensorCategory.RelativeSequence.Representatives
public import CatLib.TensorCategory.RelativeSequence.InductionComparison
public import CatLib.TensorCategory.Factorization.RegularFunctor

/-! # The regular counterexample to the literal action formulas -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ActionObstruction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
attribute [local instance] regularLinearModuleCategory
variable {k : Type v} [Field k] [IsAlgClosed k] {A C : Type (v+1)} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} W]
    [FusionCategory k A] [FusionCategory k C]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    {T : DeligneTensorProduct.{v,v+1} k C A W}
    (X : Extension A T)

/-- The action pairing and its opposite give equivalences, whereas the
formulas ending in the ordinary dual action cannot do so. -/
def Distinguishes : Prop :=
  letI := rightAction T
  letI := additive T
  letI := ExteriorRight.linear T
  letI := X.linear
  letI := RestrictAction.action X.quotient W
  letI := RestrictAction.linear_of_endofunctors X.quotient
  letI := RestrictAction.action X.inclusion X.middle
  (∃ m : A, ¬ IsZero m) ∧ IsExactModuleAction A A ∧ IsIndecomposableModuleCategory k A A ∧
    PreservesFiniteLimits X.quotient ∧
    (forward X.inclusion T X.marking).IsEquivalence ∧
    (letI := RestrictAction.right X.inclusion X.middle
     ∀ (P : Type (v+1)) [Category.{v} P] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
       (S : RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := X.middle) (N := A) (P := P) k),
       (S.lift (pairing X.inclusion T X.marking)).obj.IsEquivalence) ∧
    ¬ X.quotient.Full ∧ Obstructed.{v} X.inclusion X.quotient

theorem regular_separates (a b : SimpleClass A) (h : a ≠ b) : Distinguishes X := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient W
  let := RestrictAction.linear_of_endofunctors X.quotient
  let := RestrictAction.action X.inclusion X.middle
  let := FusionCategory.simpleUnit (C := A) k
  have nz : ∃ m : A, ¬ IsZero m := ⟨_,Simple.not_isZero (𝟙_ A)⟩
  have ta := FiniteFactorization.regular_transitive (D := A) k
  have ex := ModuleWeight.exact k ta
  have ind := ta.indecomposable k
  have ext := (canonical T X.inclusion X.quotient X.marking).2.extends_action
  have nf := not_full T (IsMultifusionCategory.semisimple (k := k)) a b h X.quotient
  refine ⟨nz,ex,ind,exact_of_monoidal T X.quotient,(exact_iff_forward X.inclusion T X.marking ext ex ind nz).mp X.exact,?_,nf,
    obstructed X.inclusion X.quotient nf⟩
  let := RestrictAction.right X.inclusion X.middle
  intro P _ _ _ _ S
  exact (exact_iff_induction X.inclusion T X.marking S ext ex ind nz).mp X.exact

end CatLib.RelativeSequence.ActionObstruction
