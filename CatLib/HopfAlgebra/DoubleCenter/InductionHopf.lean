/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The monad of induction along a morphism of Hopf algebras is a quasitriangular Hopf monad.
-/
public import CatLib.HopfAlgebra.FDRep.InductionOpmonoidal
public import CatLib.HopfAlgebra.FDRep.LeftDual
public import CatLib.CategoryTheory.AdjunctionHopfMonad.Monad

@[expose] public section
/-! # The Hopf monad of induction -/

universe u v

open TensorProduct

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- The monad `X ↦ B ⊗_A X` is a Hopf monad. -/
theorem inductionMonad_isHopfMonad : (inductionMonad φ).IsHopfMonad :=
  letI := (rigidCategory (k := k) (A := B)).toLeftRigidCategory
  (induceAdjunction (φ : A →ₐ[k] B)).isHopfMonad_toMonad

/-- The family induced by a universal R-matrix of `B` is an R-matrix of `X ↦ B ⊗_A X`, for a
Hopf algebra `A`, whose representations have duals. -/
theorem isRMatrix_inducedRMatrix {A : Type v} [Ring A] [HopfAlgebra k A] (φ : A →ₐc[k] B)
    {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) :
    letI := inductionMonad_isHopfMonad φ
    (inductionMonad φ).IsRMatrix fun X Y => inducedRMatrix φ hR X Y :=
  letI := (rigidCategory (k := k) (A := B)).toLeftRigidCategory
  letI := braidedCategory hR
  (induceAdjunction (φ : A →ₐ[k] B)).isRMatrix_braidingRMatrix

end Hopf.FDRep
