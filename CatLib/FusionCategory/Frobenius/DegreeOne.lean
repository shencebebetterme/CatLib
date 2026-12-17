/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:50:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantLocalization
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The degree-one map on the multiplicity spaces of braid coinvariants

For the map from the free invariant module on degree one to the column
module, identify its closed fiber with the ordinary complex map from
`Hom(U,X)` to the fiber at a maximal ideal. Nakayama then applies to
this concrete map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [local instance] scalarTower_columns

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] (X U : C)

local notation "R" => InvariantAlgebra X
local notation "M" => ColumnModule X U
local notation "V" => (U ⟶ X)

/-- Include a map into the degree-one generators. -/
def generatorColumn : V →ₗ[ℂ] M where
  toFun f := DirectSum.of (columns X U) 1 (f ≫ (degreeOneIso X).inv)
  map_add' f g := by rw [Preadditive.add_comp, map_add]
  map_smul' c f := by rw [Linear.smul_comp, DirectSum.of_smul ℂ]; rfl

/-- The `R`-module map induced by the degree-one generators. -/
def degreeOne : R ⊗[ℂ] V →ₗ[R] M := (generatorColumn X U).liftBaseChange R

@[simp] theorem degreeOne_tmul (r : R) (f : V) :
    degreeOne X U (r ⊗ₜ[ℂ] f) = r • generatorColumn X U f := rfl

variable (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]

/-- The map from the generators to the fiber at a closed point. -/
def fiberGenerator : V →ₗ[ℂ] ColumnFiber X U m :=
  ((toColumnFiber X U m).restrictScalars ℂ).comp (generatorColumn X U)

/-- Identify the fiber of the free module with its generating space. -/
def freeFiberEquiv : (R ⧸ m) ⊗[R] (R ⊗[ℂ] V) ≃ₗ[ℂ] V :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℂ R (R ⧸ m) (R ⧸ m) V).restrictScalars ℂ).trans
    ((TensorProduct.congr (residueEquiv X m).toLinearEquiv (LinearEquiv.refl ℂ V)).trans
      (TensorProduct.lid ℂ V))

@[simp] theorem freeFiberEquiv_symm (f : V) :
    (freeFiberEquiv X U m).symm f = 1 ⊗ₜ[R] (1 ⊗ₜ[ℂ] f) := by
  simp [freeFiberEquiv, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]

theorem degreeOne_fiber (z : (R ⧸ m) ⊗[R] (R ⊗[ℂ] V)) :
    (degreeOne X U).baseChange (R ⧸ m) z = fiberGenerator X U m (freeFiberEquiv X U m z) := by
  obtain ⟨f,rfl⟩ := (freeFiberEquiv X U m).symm.surjective z
  rw [LinearEquiv.apply_symm_apply, freeFiberEquiv_symm, LinearMap.baseChange_tmul,
    degreeOne_tmul, one_smul]
  rfl

theorem degreeOne_fiber_bijective :
    Function.Bijective ((degreeOne X U).baseChange (R ⧸ m)) ↔
      Function.Bijective (fiberGenerator X U m) := by
  rw [show ⇑((degreeOne X U).baseChange (R ⧸ m)) = (fiberGenerator X U m) ∘
    (freeFiberEquiv X U m) from funext (degreeOne_fiber X U m)]
  exact (freeFiberEquiv X U m).bijective.of_comp_iff _

/-- Localized surjectivity follows just from the degree-one generators
spanning on this fiber. -/
theorem localized_surjective_degreeOne (hs : Function.Surjective (fiberGenerator X U m)) :
    Function.Surjective (LocalizedModule.map m.primeCompl (degreeOne X U)) := by
  let := finite_columns_complex X U
  apply localized_surjective_of_fiber
  intro y
  obtain ⟨f,rfl⟩ := hs y
  exact ⟨(freeFiberEquiv X U m).symm f, by rw [degreeOne_fiber, LinearEquiv.apply_symm_apply]⟩

/-- A uniform power of `a` takes every column into the degree-one span
whenever this spanning condition holds at the closed points off `V(a)`. -/
theorem exists_power_smul_mem_degreeOne (a : Ideal R)
    (hs : ∀ (p : Ideal R) [p.IsMaximal], ¬ a ≤ p → Function.Surjective (fiberGenerator X U p)) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ y : M, r • y ∈ LinearMap.range (degreeOne X U) :=
  exists_power_smul_mem_columns X U (degreeOne X U) a
    (fun p _ hp => localized_surjective_degreeOne X U p (hs p hp))

end CatLib.Frobenius.BraidCoinvariants
