/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:42:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Projection
public import CatLib.Algebra.Cosimplicial.Tangent.TensorDual
public import CatLib.Algebra.Cosimplicial.Tangent.DeformationFibre


/-! # Tensor automorphisms after adjoining a central dual number
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
open CatLib.TensorNerve
open scoped TensorProduct
open scoped DualNumber CatLib.ModuleObjects.Dual
open CatLib.Cosimplicial SimplexCategory Simplicial

variable (k) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
  [PreservesFiniteColimits F] {n m : ℕ}
local notation "H" => ModuleObjects.lift k k[ε] F
local notation "E" => powerAlgebra F k

/-- Dual numbers on cochains coincide with actual scalar extension on the categories. -/
def dualAlgebra : Tangent.AlgebraIso (Tangent.extend E) (powerAlgebra H k) :=
  (Tangent.tensorDual E).trans (powerBase k k[ε] F)

/-- Automorphisms on the category of dual-number objects, in every arity. -/
def dualGroup : GroupIso (units (Tangent.extend E)) (powerGroup H) where
  app I := ((dualAlgebra k F).group.app I).trans ((unitsCoordinates H k).app I)
  natural {I J} f x := by
    exact ((unitsCoordinates H k).natural f _).trans
      (congrArg ((unitsCoordinates H k).app J) ((dualAlgebra k F).group.natural f x))

theorem dualAlgebra_apply (x : (End (power F n))[ε]) :
    (dualAlgebra k F).app ⦋n⦌ x =
      powerEquiv k k[ε] F n (1 ⊗ₜ[k] x.fst + ε ⊗ₜ[k] x.snd) :=
  congrArg (powerEquiv k k[ε] F n) (Dual.toTensor_apply k _ x)

/-- The exponential has exactly the expected coefficient in tensor coordinates. -/
theorem dualGroup_exp (x : End (power F n)) :
    Aut.toEnd ((dualGroup k F).app ⦋n⦌ (Tangent.exp E x)) =
      1 + powerEquiv k k[ε] F n (ε ⊗ₜ[k] x) := by
  change (dualAlgebra k F).app ⦋n⦌ ((1,x) : (End (power F n))[ε]) = _
  rw [dualAlgebra_apply, map_add]
  exact congrArg (· + powerEquiv k k[ε] F n (ε ⊗ₜ[k] x)) (map_one (powerEquiv k k[ε] F n))

/-- Specialization on automorphisms at ε = 0. -/
abbrev reducePower (n : ℕ) : Aut (power H n) →* Aut (power F n) :=
  Tangent.specialize (dualGroup k F) (unitsCoordinates F k) ⦋n⦌

theorem reducePower_exp (x : End (power F n)) :
    reducePower k F n ((dualGroup k F).app ⦋n⦌ (Tangent.exp E x)) = 1 := by
  exact (Tangent.specialize_one_iff (dualGroup k F) (unitsCoordinates F k)
    (I := ⦋n⦌) (Tangent.exp E x)).mpr (Tangent.reduce_exp E _)

end CatLib.ModuleObjects.Density
