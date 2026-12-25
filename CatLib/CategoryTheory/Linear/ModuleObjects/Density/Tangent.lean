/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:43:29 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.DualPowers


/-! # First-order gauge classes of actual tensor powers

For based deformations the representative and the gauge reduce to 1.
For the unrestricted set-theoretic fibre the gauge is allowed to reduce
to an arbitrary element of the stabilizer.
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
local notation "E" => powerAlgebra F k

abbrev PowerCocycles (n : ℕ) := Tangent.Deformation (dualGroup k F) (unitsCoordinates F k) n

/-- These are exactly the multiplicative cocycles in the kernel of reduction. -/
def exponential (n : ℕ) : Tangent.Z E n ≃ PowerCocycles k F n :=
  Tangent.expEquiv _ _ n

theorem exponential_toEnd (z : Tangent.Z E n) :
    Aut.toEnd (exponential k F n z).val =
      1 + powerEquiv k k[ε] F n (ε ⊗ₜ[k] z.val) :=
  dualGroup_exp k F z.val

/-- The linear form of Proposition 4 with a fixed trivialization,
in all positive degrees. -/
def powerLinear (n : ℕ) :
    Tangent.DeformationSpace (dualGroup k F) (unitsCoordinates F k) n ≃ₗ[k] Tangent.H E (n+1) :=
  Tangent.deformationLinear _ _ n

theorem powerLinear_exp (z : Tangent.Z E (n+1)) :
    powerLinear k F n (Tangent.ofDeformation _ _ (exponential k F _ z)) =
      Tangent.cls E _ z := Tangent.deformationLinear_exp _ _ z

variable (h : CommutativeTo n (powerAlgebra F k)) (t : m ≤ n)

/-- Fibre of specialization on unrestricted gauge classes of tensor powers. -/
abbrev PowerFibre (h : CommutativeTo n (powerAlgebra F k)) (t : m ≤ n) :=
  Tangent.DeformationFibre (dualGroup k F) (unitsCoordinates F k) h t

def powerOrbits : Quotient (Tangent.orbitSetoid h t) ≃ PowerFibre k F h t :=
  Tangent.orbitFibre _ _ _ _

def powerComparison : Tangent.H E (m+1) → PowerFibre k F h t :=
  Tangent.comparison _ _ _ _

theorem powerComparison_iff :
    Function.Bijective (powerComparison k F h t) ↔
    ∀ c : Tangent.Stabilizer h t, ∀ z : Tangent.H E (m+1), Tangent.residual h t c z = z :=
  Tangent.comparison_iff _ _ _ _

/-- In the central range there is no additional identification. -/
def powerFibreEquiv (d : m+1 ≤ cutoff n) :
    Tangent.H E (m+1) ≃ PowerFibre k F h t :=
  Tangent.comparisonEquiv _ _ _ _ d

/-- Degree one for every functor in Proposition 4. -/
def degreeOne :
    Tangent.H E 1 ≃ PowerFibre k F (one_commutative F k) (m := 0) (by decide) :=
  powerFibreEquiv k F _ _ (by decide)

variable (C) in
/-- Degree two for the identity functor. -/
def identityTwo :
    Tangent.H (powerAlgebra (𝟭 C) k) 2 ≃
      PowerFibre k (𝟭 C) (two_commutative k C) (m := 1) (by decide) :=
  powerFibreEquiv k (𝟭 C) _ _ (by decide)

end CatLib.ModuleObjects.Density
