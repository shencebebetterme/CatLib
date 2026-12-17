/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:35:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndBimodule
public import CatLib.FusionCategory.Frobenius.IndRotation
public import CatLib.FusionCategory.Frobenius.TraceExact
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-! # Derived trace for the infinite braid algebra

This constructs the functor in Proposition 3.1 on all internal bimodules,
including the natural isomorphism (3.1) on the free bimodule functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory Limits Opposite
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Rotation
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    (B : C) [MonObj B] {k : Type*} [Field k] [Linear k C] (p : Rotation k C)

/-- Natural form of (3.1) with respect to the middle variable. -/
def traceFreeIso : freeBimodFunctor B ⋙ traceFunctor B p ≅
    tensorLeft B ⋙ (linearCoyoneda k C).obj (op (𝟙_ C)) :=
  (NatIso.ofComponents (fun V => (traceFunctor_free B p V).symm.toModuleIso)
    (by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (trace_free_natural B p f x).symm)).symm

end Rotation

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (p : PivotalStructure C) (B : Ind C) [MonObj B]

/-- The extension of the original pivotal rotation to all invariant tensors. -/
def indRotation : Rotation ℂ (Ind C) where
  rot := IndTensor.rotation ℂ p
  first := IndTensor.rotation_first ℂ p
  rest := IndTensor.rotation_rest ℂ p
  twice := IndTensor.rotation_twice ℂ p
  tensor := IndTensor.rotation_tensor ℂ p
  onPair := IndTensor.rotation_invariants ℂ p

/-- The trace functor of an arbitrary algebra in the ind-completion. -/
abbrev indTrace := Rotation.traceFunctor B (indRotation p)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian Rotation.trace_additive ind_resolutions

theorem indTrace_rightExact : PreservesFiniteColimits (indTrace p B) :=
  let := ind_projective ℂ (𝟙_ (Ind C))
  Rotation.trace_rightExact B (indRotation p)

/-- Derived trace of the regular bimodule. -/
def derivedTrace (n : ℕ) : ModuleCat ℂ :=
  ((indTrace p B).leftDerived n).obj (Bimod.regular (Mon.mk B))

/-- Compute the derived trace by an arbitrary projective resolution. -/
def derivedTraceIso (P : ProjectiveResolution (Bimod.regular (Mon.mk B))) (n : ℕ) :
    derivedTrace p B n ≅
      ((indTrace p B).mapHomologicalComplex _ |>.obj P.complex).homology n :=
  P.isoLeftDerivedObj (indTrace p B) n

/-- In degree zero this is the quotient by the first Hochschild boundary. -/
def derivedTraceZero : derivedTrace p B 0 ≅
    ModuleCat.of ℂ (Rotation.traceSpace B (indRotation p) (MonObj.mul (X := B))
      (MonObj.mul (X := B))) :=
  let := indTrace_rightExact p B
  (indTrace p B).leftDerivedZeroIsoSelf.app (Bimod.regular (Mon.mk B))

open BraidCoinvariants.IndAlgebra

/-- Formula (3.1) for the full infinite braid coinvariant algebra. -/
abbrev coinvariant_trace_free (X : C) (V : Ind C) :
    (indTrace p (total X)).obj (freeBimod (total X) V) ≃ₗ[ℂ]
      (𝟙_ (Ind C) ⟶ total X ⊗ V) :=
  Rotation.traceFunctor_free (total X) (indRotation p) V

end CatLib.Frobenius.Hochschild
