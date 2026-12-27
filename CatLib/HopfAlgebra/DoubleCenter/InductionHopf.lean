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

open CategoryTheory MonoidalCategory CatLib.Bimonad

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- The monad `X ↦ B ⊗_A X` is a Hopf monad. -/
theorem inductionMonad_fusion :
    LeftFusionInvertible (inductionMonad φ) ∧ RightFusionInvertible (inductionMonad φ) :=
  letI := (rigidCategory (k := k) (A := B)).toLeftRigidCategory
  (induceAdjunction (φ : A →ₐ[k] B)).isHopfMonad_toMonad

/-- On a rigid category of representations the induction monad has both antipodes. -/
theorem inductionMonad_hopf [RigidCategory (FDRep k A)] :
    CatLib.Bimonad.Hopf (inductionMonad φ) :=
  (hopf_iff_fusion _).mpr (inductionMonad_fusion φ)

end Hopf.FDRep
