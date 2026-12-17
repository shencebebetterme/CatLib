/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:07:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalizedAlgebra
public import CatLib.FusionCategory.Frobenius.FiberModel
public import CatLib.FusionCategory.Frobenius.PointReduction

/-! # Reducing the local algebra to the actual closed fiber

At a point of the base algebra over a maximal ideal of the invariants,
reduction carries the transported multiplication to the product represented
on the closed fiber. Thus its degree-one generator preserves the monoid
structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory RingExtension
open scoped TensorProduct ScalarExtension CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace BaseColumns
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (L : Type*) [CommRing L] [Algebra (InvariantAlgebra X) L]
    [Algebra ℂ L] [IsScalarTower ℂ (InvariantAlgebra X) L] {U V : C}
    (m : Ideal (InvariantAlgebra X)) [m.IsMaximal] (φ : L →ₐ[ℂ] ℂ)
    (hφ : ∀ r, φ (algebraMap (InvariantAlgebra X) L r) = evaluation X m r)

local notation "R" => InvariantAlgebra X
local notation "T" => fun Y => L ⊗[R] ColumnModule X Y
local notation "J" => RingExtension.ofObj ℂ L
local notation "F" => reduce C φ

def residueHom : L →ₐ[R] R ⧸ m where
  __ := ((residueEquiv X m).symm.toAlgHom.comp φ).toRingHom
  commutes' r := by
    change (residueEquiv X m).symm (φ (algebraMap R L r)) = Ideal.Quotient.mk m r
    rw [hφ]
    exact (residueEquiv X m).symm_apply_apply _

def reduceColumns (U : C) : (T) U →ₗ[R] ColumnFiber X U m :=
  TensorProduct.map (residueHom X L m φ hφ).toLinearMap LinearMap.id

omit [IsScalarTower ℂ (InvariantAlgebra X) L] in
theorem reduceColumns_tmul (a : L) (f : ColumnModule X U) :
    reduceColumns X L m φ hφ U (a ⊗ₜ[R] f) = φ a • toColumnFiber X U m f := by
  change (residueEquiv X m).symm (φ a) ⊗ₜ[R] f = φ a • ((1 : R ⧸ m) ⊗ₜ[R] f)
  rw [TensorProduct.smul_tmul']
  apply congrArg (fun b : R ⧸ m => b ⊗ₜ[R] f)
  have e := (residueEquiv X m).symm.commutes (φ a)
  exact e.trans (Algebra.algebraMap_eq_smul_one _)

omit [IsScalarTower ℂ (InvariantAlgebra X) L] in
theorem reduceColumns_one (f : ColumnModule X U) :
    reduceColumns X L m φ hφ U (1 ⊗ₜ[R] f) = toColumnFiber X U m f := by
  change residueHom X L m φ hφ 1 ⊗ₜ[R] f = 1 ⊗ₜ[R] f
  rw [map_one]

variable (D : FiberModel X m)

/-- Specializing a free column and then evaluating on the generator gives
the same column as specializing its image in the base-changed module. -/
theorem reduce_comparison (f : (J) U ⟶ (J) X) :
    reduceColumns X L m φ hφ U (comparison X L U f) =
      D.equiv U ((F).map f ≫ D.generator) := by
  induction f using LinearTensorProduct.hom_induction with
  | add f g p q =>
    rw [Functor.map_add, Preadditive.add_comp, map_add, map_add, map_add, p, q]
  | tmul a f =>
    change reduceColumns X L m φ hφ U (comparison X L U ((a : L) ⊗ₜ[ℂ] f)) =
      D.equiv U ((φ a • f) ≫ D.generator)
    rw [comparison_tmul, reduceColumns_tmul, Linear.smul_comp, map_smul, D.equiv_generator]
    rfl

variable (h : GeneratedFreely X L)

include hφ in
theorem reduce_unitMap :
    (F).map (unitMap X L h) ≫ D.generator = MonObj.one (X := D.A) := by
  apply (D.equiv (𝟙_ C)).injective
  have ht := reduce_comparison X L m φ hφ D (U := 𝟙_ C) (unitMap X L h)
  rw [comparison_unitMap, reduceColumns_one] at ht
  exact ht.symm.trans D.equiv_unit.symm

include hφ in
theorem reduce_mulMap :
    (F).map (mulMap X L h) ≫ D.generator = (D.generator ⊗ₘ D.generator) ≫ D.product := by
  apply (D.equiv (X ⊗ X)).injective
  have ht := reduce_comparison X L m φ hφ D (U := X ⊗ X) (mulMap X L h)
  rw [comparison_mulMap, reduceColumns_one] at ht
  refine ht.symm.trans ?_
  rw [D.equiv_product, ← Category.id_comp D.generator, D.equiv_generator]
  exact (fiberProduct_mk X m (generatorColumn X X (𝟙 X)) (generatorColumn X X (𝟙 X))).symm

include hφ in
/-- The actual degree-one generator is an algebra morphism from the
specialized scalar-extension object to the representing algebra. -/
theorem isMonHom_generator :
    letI := monObj X L h
    IsMonHom (show (F).obj ((J) X) ⟶ D.A from D.generator) := by
  let := monObj X L h
  constructor
  · change (𝟙 _ ≫ (F).map (unitMap X L h)) ≫ D.generator = _
    rw [Category.id_comp]
    exact reduce_unitMap X L m φ hφ D h
  · change (𝟙 _ ≫ (F).map (mulMap X L h)) ≫ D.generator = _
    rw [Category.id_comp]
    exact reduce_mulMap X L m φ hφ D h

end BaseColumns

end CatLib.Frobenius.BraidCoinvariants
