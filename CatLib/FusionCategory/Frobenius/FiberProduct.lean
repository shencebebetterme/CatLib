/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:55:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnProduct
public import CatLib.FusionCategory.Frobenius.RepresentFiber

/-! # Multiplication on the residue fiber

Extend the column product in both variables to the residue field at a
closed point. Surjectivity of the quotient maps descends naturality,
associativity, braided commutativity and the left unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (m : Ideal (InvariantAlgebra X)) {U V W : C}

local notation "R" => InvariantAlgebra X
local notation "F" => fun Y => ColumnFiber X Y m

/-- The multiplication of the column modules extended to the residue field. -/
def fiberProduct (U V : C) : (F) U →ₗ[ℂ] (F) V →ₗ[ℂ] (F) (U ⊗ V) :=
  (((LinearMap.baseChangeHom R (R ⧸ m) _ _).comp (columnProduct X U V)).liftBaseChange
    (R ⧸ m)).restrictScalars₁₂ ℂ ℂ

theorem fiberProduct_mk (f : ColumnModule X U) (g : ColumnModule X V) :
    fiberProduct X m U V (toColumnFiber X U m f) (toColumnFiber X V m g) =
      toColumnFiber X (U ⊗ V) m (columnProduct X U V f g) := by
  change (((LinearMap.baseChangeHom R (R ⧸ m) _ _).comp (columnProduct X U V)).liftBaseChange
    (R ⧸ m)) (1 ⊗ₜ[R] f) (1 ⊗ₜ[R] g) = _
  rw [LinearMap.liftBaseChange_one_tmul]
  exact LinearMap.baseChange_tmul _ _ _

theorem fiberProduct_naturality {U' V' : C} (u : U' ⟶ U) (v : V' ⟶ V) (f : (F) U) (g : (F) V) :
    fiberProduct X m U' V' (fiberMap X m u f) (fiberMap X m v g) =
      fiberMap X m (u ⊗ₘ v) (fiberProduct X m U V f g) := by
  obtain ⟨a,rfl⟩ := toColumnFiber_surjective X U m f
  obtain ⟨b,rfl⟩ := toColumnFiber_surjective X V m g
  rw [fiberMap_mk, fiberMap_mk, fiberProduct_mk, fiberProduct_mk, fiberMap_mk,
    columnProduct_naturality]

theorem fiberProduct_assoc (f : (F) U) (g : (F) V) (h : (F) W) :
    fiberProduct X m (U ⊗ V) W (fiberProduct X m U V f g) h =
      fiberMap X m (α_ U V W).hom (fiberProduct X m U (V ⊗ W) f (fiberProduct X m V W g h)) := by
  obtain ⟨a,rfl⟩ := toColumnFiber_surjective X U m f
  obtain ⟨b,rfl⟩ := toColumnFiber_surjective X V m g
  obtain ⟨c,rfl⟩ := toColumnFiber_surjective X W m h
  rw [fiberProduct_mk, fiberProduct_mk, fiberProduct_mk, fiberProduct_mk, fiberMap_mk,
    columnProduct_assoc]

theorem fiberProduct_braid (f : (F) U) (g : (F) V) :
    fiberProduct X m U V f g = fiberMap X m (β_ U V).hom (fiberProduct X m V U g f) := by
  obtain ⟨a,rfl⟩ := toColumnFiber_surjective X U m f
  obtain ⟨b,rfl⟩ := toColumnFiber_surjective X V m g
  rw [fiberProduct_mk, fiberProduct_mk, fiberMap_mk, columnProduct_braid]

theorem fiberProduct_unit (f : (F) U) :
    fiberProduct X m (𝟙_ C) U (toColumnFiber X (𝟙_ C) m 1) f = fiberMap X m (λ_ U).hom f := by
  obtain ⟨a,rfl⟩ := toColumnFiber_surjective X U m f
  rw [fiberProduct_mk, fiberMap_mk, columnProduct_unit]

end CatLib.Frobenius.BraidCoinvariants
