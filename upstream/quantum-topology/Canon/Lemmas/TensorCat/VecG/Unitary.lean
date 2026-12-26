/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces over the complex numbers in the matrix model: the unitary structure.
-/
public import Canon.Lemmas.TensorCat.VecG.AdjointSqrt
public import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
public import Canon.TensorCat.Unitary

@[expose] public section
/-! # `Vec_G^ω` over the complex numbers as a unitary fusion category -/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section Fusion

variable {G : Type v} [Group G] {ω : mulCocycles₃ G ℂˣ}

/-- The dagger of `Vec_G^ω` over the complex numbers: the conjugate transpose. -/
instance instDaggerCategory : DaggerCategory (VecG ℂ ω) where
  dagger :=
    { toFun := adjoint
      map_add' := adjoint_add
      map_smul' := adjoint_smul }
  dagger_comp := adjoint_comp
  dagger_dagger := adjoint_adjoint

end Fusion

end VecG

end TensorCat
