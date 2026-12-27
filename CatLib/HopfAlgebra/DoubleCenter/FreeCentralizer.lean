/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The representations of a finite-dimensional Hopf algebra are centralizable on the right.
-/
public import CatLib.TensorCategory.ModuleAdjoint.RightAction
public import CatLib.CategoryTheory.Monad.HopfMonad.Opposite
public import CatLib.HopfAlgebra.FDRep.LeftDual
public import CatLib.TensorCategory.Center.Coend.CentralizerOfConjCoend
public import CatLib.HopfAlgebra.DoubleCenter.FreeCoend

@[expose] public section
/-!
# The centralizer of the monoidal opposite of `H`-mod

The representations `D(H) ⊗_H X` with their universal families give a coend of every
`(Y, Z) ↦ Z ⊗ X ⊗ Y^∨`: the monoidal opposite of the representations of `H` is centralizable.
-/

noncomputable section

universe u

namespace Hopf.DoubleCenter

open CategoryTheory MonoidalCategory

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The tensor order for the right centre. -/
@[instance_reducible] def oppositeRigid : RigidCategory (FDRep k H)ᴹᵒᵖ :=
  letI := FDRep.rigidCategory (k := k) (A := H)
  letI := CatLib.TensorCategory.rightRigidCategoryMop (FDRep k H)
  letI := CatLib.TensorCategory.leftRigidCategoryMop (FDRep k H)
  {}

attribute [local instance] oppositeRigid

/-- The monoidal opposite of the representations of `H` is centralizable. -/
theorem nonempty_centralizer : Nonempty (Centralizer (FDRep k H)ᴹᵒᵖ) :=
  ⟨CentralMonad.centralizerOfConjCoend fun V => freeConjCoend V.unmop⟩

end Hopf.DoubleCenter
