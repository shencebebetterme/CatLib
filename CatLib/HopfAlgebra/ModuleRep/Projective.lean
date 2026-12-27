/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:34:10 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Exact
public import CatLib.HopfAlgebra.FiniteModuleRep.Braided
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Projective modules and tensoring by finite-dimensional representations

Tensoring on the right with a finite module has an exact right adjoint
on the entire module category, using the antipode dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep.Diagonal
open CategoryTheory MonoidalCategory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- A module of finite vector space dimension has a right dual in the
category of all modules. The algebra may be infinite dimensional. -/
@[instance_reducible] def rightDual (M : Diagonal k H) [FiniteDimensional k ((forget k H).obj M)] :
    HasRightDual M := by
  let J := FiniteModuleRep.toAll k H ⋙
    (Monoidal.equivalenceTransported (moduleEquivalence k H)).functor
  let X : FiniteModuleRep k H := {
    V := ((ofModule k H).obj M).V
    ρ := ((ofModule k H).obj M).ρ
    finite := (inferInstance : FiniteDimensional k ((forget k H).obj M)) }
  exact HasRightDual.mk (J.obj (Xᘁ)) (exact := mapExactPairing J X (Xᘁ))

theorem projective_tensor (P M : Diagonal k H) [h : Projective P]
    [FiniteDimensional k ((forget k H).obj M)] : Projective (P ⊗ M) := by
  let := rightDual M
  exact (tensorRightAdjunction M Mᘁ).map_projective P h

theorem finite_tensor (P M : Diagonal k H) [FiniteDimensional k ((forget k H).obj P)]
    [FiniteDimensional k ((forget k H).obj M)] :
    FiniteDimensional k ((forget k H).obj (P ⊗ M)) :=
  have : FiniteDimensional k ((forget k H).obj P ⊗ (forget k H).obj M : ModuleCat k) :=
    inferInstanceAs (FiniteDimensional k (TensorProduct k ((forget k H).obj P) ((forget k H).obj M)))
  Module.Finite.equiv (Functor.Monoidal.μIso (forget k H) P M).toLinearEquiv

end CatLib.ModuleRep.Diagonal
