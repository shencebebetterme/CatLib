/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.LinearDescent
public import CatLib.TensorCategory.LocalModule.Braided

/-! # Bilinearity of tensor products of local modules

The forgetful functor has epimorphic tensorators, so additivity and linearity
descend from the ambient category.
-/

@[expose] public section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.LocalModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

instance epi_forget_tensorator (M N : LocalModules A) : Epi (Functor.LaxMonoidal.μ (forget A) M N) := by
  rw [forget_tensorator]
  exact inferInstanceAs (Epi (RightModules.tensorQuotient M.obj N.obj))

variable [Preadditive C] [MonoidalPreadditive C]

instance monoidalPreadditive : MonoidalPreadditive (LocalModules A) :=
  monoidalPreadditiveOfEpiTensorators (forget A)

variable (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance monoidalLinear : MonoidalLinear k (LocalModules A) :=
  monoidalLinearOfEpiTensorators (forget A) k

end CatLib.LocalModules
