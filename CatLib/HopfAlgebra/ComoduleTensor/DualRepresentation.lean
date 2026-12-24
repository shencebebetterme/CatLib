/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:35:27 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Basic
public import CatLib.HopfAlgebra.FiniteCoend
public import CatLib.HopfAlgebra.FiniteModuleRep.Equivalence

/-! # Finite comodules as representations of the convolution dual

For a finite coalgebra every finite-dimensional module over the dual
is rational. This gives an equivalence over the underlying vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Category Limits MonoidalCategory
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
open WithConv FiniteModuleRep
variable (k H : Type u) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "D" => WithConv (H →ₗ[k] k)
local notation "C" => FiniteRightComodule k H
local notation "E" => WithConv.linearEquiv k (H →ₗ[k] k)

variable [FiniteDimensional k H]

local instance finiteDual : FiniteDimensional k (D) :=
  FiniteDimensional.of_injective (E).toLinearMap (E).injective

/-- The equivalence with finite representations of the convolution algebra. -/
def representationEquivalence : C ≌ FiniteModuleRep k (D) :=
  (dualEquivalence k H).trans (FiniteModuleRep.fgEquivalence k (D)).symm

instance : (representationEquivalence k H).functor.Linear k :=
  inferInstanceAs (((dualEquivalence k H).functor ⋙ FiniteModuleRep.ofFG k (D)).Linear k)

instance : (representationEquivalence k H).functor.Additive := by
  exact ⟨rfl⟩

/-- Under the equivalence the action is contraction of the coaction. -/
theorem dual_action (X : FiniteRightComodule k H) (f : D) (x : X.obj) :
    ((representationEquivalence k H).functor.obj X).ρ f x =
      finiteRational.contract X.obj f.ofConv (X.coaction.coact x) :=
  (finiteRational.contract_coact (E) X f x).symm

end CatLib.FiniteRightComodule
