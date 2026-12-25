/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:32:43 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Cosimplicial
public import CatLib.CategoryTheory.Monoidal.TensorNerve.CoordinateChange
public import CatLib.Algebra.Cosimplicial.Tangent.Tensor


/-! # Finite projective base change of Davydov's cosimplicial algebra

The maps are comparisons of algebras over the ground ring. In particular
their induced maps of additive cohomology respect the cup product.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
open CatLib.TensorNerve
open scoped TensorProduct

open CatLib.Cosimplicial.Tangent SimplexCategory Simplicial
variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
  [PreservesFiniteColimits F] {n m : ℕ}

/-- The comparison of Proposition 3 on coherent systems of interval products. -/
def diagramBase :
    AlgebraIso (Cosimplicial.Tangent.tensor K (endomorphisms F k))
      (endomorphisms (lift k K F) k) where
  app I := cochainEquiv k K F I.len
  natural f x := cochainEquiv_natural k K F f.toOrderHom x

/-- Proposition 3 in ordinary tensor-power coordinates, for commutative
finite projective coefficients. -/
def powerBase :
    AlgebraIso (Cosimplicial.Tangent.tensor K (powerAlgebra F k))
      (powerAlgebra (lift k K F) k) :=
  (((algebraCoordinates F k).symm.tensor K).trans (diagramBase k K F)).trans
    (algebraCoordinates (lift k K F) k)

/-- The algebra equivalence in an individual degree. -/
abbrev powerEquiv (n : ℕ) : K ⊗[k] End (power F n) ≃ₐ[k] End (power (lift k K F) n) :=
  (powerBase k K F).app ⦋n⦌

theorem powerEquiv_tmul (a : K) (s : End (power F n)) :
    powerEquiv k K F n (a ⊗ₜ[k] s) =
      endPower (lift k K F) n k
        (cochainEquiv k K F n (a ⊗ₜ[k] (endPower F n k).symm s)) := rfl

theorem powerEquiv_natural {I J : SimplexCategory} (f : I ⟶ J) (a : K) (s : End (power F I.len)) :
    (powerAlgebra (lift k K F) k).map f (powerEquiv k K F I.len (a ⊗ₜ[k] s)) =
      powerEquiv k K F J.len (a ⊗ₜ[k] (powerAlgebra F k).map f s) :=
  (powerBase k K F).natural f (a ⊗ₜ[k] s)

end CatLib.ModuleObjects.Density
