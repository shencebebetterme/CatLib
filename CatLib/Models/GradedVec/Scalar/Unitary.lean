/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces over the complex numbers in the matrix model: the unitary structure.
-/
public import CatLib.Models.GradedVec.Scalar.AdjointSqrt
public import CatLib.Models.GradedVec.Scalar.PushforwardBraided
public import CatLib.FusionCategory.Unitarity.Linear

@[expose] public section
open CatLib
/-! # `Vec_G^ω` over the complex numbers as a unitary fusion category -/

universe v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

section Fusion

variable {G : Type v} [Group G] {ω : associatorCocycles G ℂˣ}

/-- The dagger of `Vec_G^ω` over the complex numbers: the conjugate transpose. -/
instance instDaggerCategory : DaggerCategory (VecG ℂ ω) :=
  DaggerCategory.ofInvolution (fun ⦃_ _⦄ => adjoint)
    (fun ⦃_ _ _⦄ => adjoint_comp) (fun ⦃_ _⦄ => adjoint_adjoint)

instance daggerLinear : DaggerLinear (VecG ℂ ω) where
  add := adjoint_add
  smul := adjoint_smul

end Fusion

end VecG

end CatLib.TensorCategory
