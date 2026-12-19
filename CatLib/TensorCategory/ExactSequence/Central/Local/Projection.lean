/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:18:42 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Tensor

/-! # The local forgetful functor for the algebra of a monoidal adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor MonoidalEM
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000

variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] MonoidalKleisli.ofAdjunction
local notation "T" => a.toMonad
local notation "K" => Monad.comparison a
local notation "M" => Mon.X (inducedUnitAlgebra a)
local notation "P" => rightModuleMonad (M)
variable [ProjectionFormula a]
attribute [local instance] centralMonad central_monoidal central_strength
open scoped TensorFunctor
open CategoryTheory.Monoidal
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection
set_option backward.isDefEq.respectTransparency false

theorem induced_canonical : Canonical (M) where
  left := left_canonical a
  eq := exchange_canonical a

variable [HasReflexiveCoequalizers C] [Polyad.TensorExact C]
attribute [local instance] induced_canonical lax

/-- Corollary 6.28. The equivalence uses the actual local action in the
center and the comparison is the identity on underlying objects. -/
theorem projection_local :
    (comparisonIso (M)).hom.IsMonoidal ∧
      ∀ A, (comparisonIso (M)).hom.app A =
        𝟙 ((RelativeCenter.induced (P).adj).obj A) :=
  ⟨comparison_monoidal _,comparison_identity _⟩

end CatLib.CentralLocal
