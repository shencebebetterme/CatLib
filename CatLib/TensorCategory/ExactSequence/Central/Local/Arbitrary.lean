/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:26:22 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Projection
public import CatLib.CategoryTheory.Monoidal.Strength.CentralMonad

/-! # Local modules over an arbitrary commutative central monoid -/

@[expose] public section
noncomputable section
namespace CatLib.CentralStrength
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor MonoidalEM
open CategoryTheory.Monoidal CentralLocal
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M]
local notation "P" => rightModuleMonad M
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] monoidalMonad

theorem invertible : InvertibleStrength (P) where
  left X Y := by
    change IsIso (((P).η.app X ▷ (P).obj Y) ≫ (strengths M).tensor X Y)
    rw [CommutingStrengths.from_left]
    change IsIso (α_ X Y M).inv
    infer_instance
  right X Y := by
    change IsIso (((P).obj X ◁ (P).η.app Y) ≫ (strengths M).tensor X Y)
    rw [CommutingStrengths.from_right]
    change IsIso (r M X Y)
    unfold r
    infer_instance

attribute [local instance] invertible

theorem canonical : Canonical M where
  left X Y := (strengths M).from_left X Y
  eq X Y := by
    unfold exchange
    let := (invertible M).left X Y
    apply (cancel_mono (((P).η.app X ▷ (P).obj Y) ≫ μ (P).toFunctor X Y)).mp
    rw [assoc,IsIso.inv_hom_id,comp_id,assoc]
    have h : ((P).η.app X ▷ (P).obj Y) ≫ μ (P).toFunctor X Y = (α_ X Y M).inv :=
      (strengths M).from_left X Y
    rw [h]
    exact (strengths M).from_right X Y

variable [HasReflexiveCoequalizers C] [Polyad.TensorExact C]
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection canonical lax

theorem relative (A B : RightModules M) :
    ReflexiveQuotient (A.a ▷ B.A)
      ((α_ A.A M B.A).hom ≫ A.A ◁ CentralMonObj.leftAction (RightModules.action B))
      (q A B) := by
  have h := balanced A B
  erw [Canonical.eq,assoc,← whiskerLeft_comp] at h
  exact h

/-- Theorem 6.27, with both braided functors. -/
def schauenburg :
    (equivalenceTransported (equivalence M)).functor.Braided ×
    (equivalenceTransported (equivalence M)).inverse.Braided :=
  braided_equivalence M

theorem comparison :
    (comparisonIso M).hom.IsMonoidal ∧
      ∀ A, (comparisonIso M).hom.app A = 𝟙 ((RelativeCenter.induced (P).adj).obj A) :=
  ⟨comparison_monoidal _,comparison_identity _⟩

end CatLib.CentralStrength
