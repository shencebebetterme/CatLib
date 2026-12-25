/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:52:26 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Action
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Alternation
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Exact
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Tangent
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed


/-! # When primitive cups become equal after forgetting the trivialization

The comparison is the actual map into the fibre on multiplicative
two-classes for dual-number extension of the forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "B" => algebra k H
open CatLib.Cosimplicial.Tangent
local notation "hB" => commutative k H
local notation "hU" => one_commutative U k
local notation "P" => skewPrimitive k (1 : H) 1

local instance : HasFiniteBiproducts 𝒱 := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance : HasFiniteBiproducts 𝒞 := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance (X : 𝒱) : PreservesFiniteColimits (tensorRight X) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

variable (k H)

/-- The ordinary fibre at the unit in degree two. -/
abbrev Full := Density.PowerFibre k U hU (le_refl 1)

/-- Comparison for the actual extended functor in Proposition 4. -/
abbrev toFull : Tangent.H (powerAlgebra U k) 2 → Full k H :=
  Density.powerComparison k U hU (le_refl 1)

/-- Full fibre in bar coordinates, retaining the residual action. -/
def barFibre : Tangent.Fibre hB (le_refl 1) ≃ Full k H :=
  ((powerComparison k H).fibre hB hU (le_refl 1) (le_refl 1)).trans
    (changeFibre (Density.dualGroup k U) (unitsCoordinates U k) hU (le_refl 1))

variable {k H}

theorem barFibre_compare (t : Tangent.H (B) 2) :
    barFibre k H (Tangent.compare hB (le_refl 1) t) =
      toFull k H ((powerComparison k H).cohomology _ t) := by
  rw [barFibre, Equiv.trans_apply, Tangent.AlgebraIso.fibre_compare]
  rw [toFull, Density.powerComparison, Tangent.comparison, Function.comp_apply]

/-- A pair of primitives as a class of the original functor. -/
def pairClass (b c : P) : Tangent.H (powerAlgebra U k) 2 :=
  cupH (powerAlgebra U k) rfl (primitiveEquiv k H b) (primitiveEquiv k H c)

theorem pairClass_eq (b c : P) :
    pairClass b c = (powerComparison k H).cohomology 2
      (cupH (B) rfl (primitiveClasses k H b) (primitiveClasses k H c)) :=
  ((powerComparison k H).cohomology_cup (show 1 + 1 = 2 by rfl)
    (primitiveClasses k H b) (primitiveClasses k H c)).symm

theorem same_class (a : groupLikes k H) (b c : P) :
    toFull k H (pairClass b c) =
      toFull k H (pairClass (conjugatePrimitive a b) (conjugatePrimitive a c)) := by
  rw [pairClass_eq, pairClass_eq, ← barFibre_compare, ← barFibre_compare]
  exact congrArg (barFibre k H) ((compare_eq hB (le_refl 1) _ _).mpr ⟨_, moves_cup a b c⟩)

theorem comparison_zero (t : Tangent.H (powerAlgebra U k) 2) :
    toFull k H 0 = toFull k H t ↔ t = 0 := by
  let e := (powerComparison k H).cohomology 2
  obtain ⟨z,rfl⟩ := e.surjective t
  change toFull k H 0 = toFull k H ((powerComparison k H).cohomology 2 z) ↔ _
  rw [← map_zero ((powerComparison k H).cohomology 2), ← barFibre_compare,
    ← barFibre_compare, (barFibre k H).injective.eq_iff, compare_eq]
  constructor
  · rintro ⟨c, p⟩
    rw [map_zero] at p
    exact congrArg e p.symm
  · intro p
    have hz : z = 0 := e.injective p
    exact ⟨1, (map_zero _).trans hz.symm⟩

variable [Coalgebra.IsCocomm k H]

variable (k H) in
/-- Alternation on classes of tensor cochains. -/
def powerAlternate : Tangent.H (powerAlgebra U k) 2 →ₗ[k] T₂ :=
  (alternate k H).comp ((powerComparison k H).cohomology 2).symm.toLinearMap

theorem powerAlternate_pair (b c : P) :
    powerAlternate k H (pairClass b c) = b.val ⊗ₜ[k] c.val - c.val ⊗ₜ[k] b.val := by
  rw [pairClass_eq, powerAlternate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, alternate_cup]

end CatLib.ModuleObjects.Diagonal.Bar.Residual
