/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:17:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.UnitHom
public import CatLib.CategoryTheory.Monoidal.SumOfUnits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # The unit Hom functor with small values

Finite-dimensional `Hom(𝟙,X)` admits coordinates in the universe of `k`,
regardless of the universe of the source Hom spaces. The tensorator and
braiding below are the canonical ones on maps out of the unit, expressed
through these coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitHom.Small
open CategoryTheory MonoidalCategory BraidedCategory Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [∀ X : C, Module.Finite k (𝟙_ C ⟶ X)]

/-- A small model of `Hom(𝟙,X)` with one coordinate for each basis vector. -/
def space (X : C) : ModuleCat.{w} k :=
  ModuleCat.of k (Fin (Module.finrank k (𝟙_ C ⟶ X)) → k)

/-- The coordinate equivalence for the unit Hom space. -/
def coord (X : C) : (𝟙_ C ⟶ X) ≃ₗ[k] space k X :=
  (Module.finBasis k (𝟙_ C ⟶ X)).equivFun

/-- Postcomposition in finite coordinates. -/
def functor : C ⥤ ModuleCat.{w} k where
  obj X := space k X
  map {X Y} f := ModuleCat.ofHom ((coord k Y).toLinearMap ∘ₗ
    Linear.rightComp k (𝟙_ C) f ∘ₗ (coord k X).symm.toLinearMap)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change coord k X ((coord k X).symm x ≫ 𝟙 X) = x
    simp
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change coord k Z ((coord k X).symm x ≫ f ≫ g) =
      coord k Z ((coord k Y).symm (coord k Y ((coord k X).symm x ≫ f)) ≫ g)
    simp

theorem map_apply {X Y : C} (f : X ⟶ Y) (x : space k X) :
    (functor k).map f x = coord k Y ((coord k X).symm x ≫ f) := rfl

@[simp] theorem map_coord {X Y : C} (f : X ⟶ Y) (a : 𝟙_ C ⟶ X) :
    (functor k).map f (coord k X a) = coord k Y (a ≫ f) := by
  rw [map_apply, LinearEquiv.symm_apply_apply]

instance : (functor (C := C) k).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change coord k Y ((coord k X).symm x ≫ (f + g)) =
      coord k Y ((coord k X).symm x ≫ f) + coord k Y ((coord k X).symm x ≫ g)
    rw [Preadditive.comp_add, map_add]

instance : (functor (C := C) k).Linear k where
  map_smul {X Y} f a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change coord k Y ((coord k X).symm x ≫ (a • f)) = a • coord k Y ((coord k X).symm x ≫ f)
    rw [Linear.comp_smul, map_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The tensorator acts by `f ⊗ g ↦ λ⁻¹ ≫ (f ⊗ g)` on coordinate vectors. -/
def tensorator (X Y : C) : (functor k).obj X ⊗ (functor k).obj Y ⟶ (functor k).obj (X ⊗ Y) :=
  ModuleCat.ofHom ((coord k (X ⊗ Y)).toLinearMap ∘ₗ
    Linear.leftComp k _ (λ_ (𝟙_ C)).inv ∘ₗ
    TensorProduct.lift (tensorHomLinear₂ k (𝟙_ C) X (𝟙_ C) Y) ∘ₗ
    TensorProduct.map (coord k X).symm.toLinearMap (coord k Y).symm.toLinearMap)

theorem tensorator_apply (X Y : C) (x : space k X) (y : space k Y) :
    tensorator k X Y (x ⊗ₜ[k] y) =
      coord k (X ⊗ Y) ((λ_ (𝟙_ C)).inv ≫ ((coord k X).symm x ⊗ₘ (coord k Y).symm y)) := rfl

@[simp] theorem tensorator_coord (X Y : C) (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) :
    tensorator k X Y (coord k X f ⊗ₜ[k] coord k Y g) =
      coord k (X ⊗ Y) ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) := by
  rw [tensorator_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The map `r ↦ r id_𝟙` in coordinates. -/
def unitMap : 𝟙_ (ModuleCat.{w} k) ⟶ (functor (C := C) k).obj (𝟙_ C) :=
  ModuleCat.ofHom ((coord k (𝟙_ C)).toLinearMap ∘ₗ LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp] theorem unitMap_apply (a : k) :
    unitMap (C := C) k a = coord k (𝟙_ C) (a • 𝟙 _) := rfl

instance : (functor (C := C) k).LaxMonoidal := Functor.LaxMonoidal.ofTensorHom
  (ε := unitMap k)
  (μ := tensorator k)
  (μ_natural := by
    intro X X' Y Y' f g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p q
    obtain ⟨a,rfl⟩ := (coord k X).surjective p
    obtain ⟨b,rfl⟩ := (coord k Y).surjective q
    change tensorator k X' Y' ((functor k).map f (coord k X a) ⊗ₜ[k]
        (functor k).map g (coord k Y b)) =
      (functor k).map (f ⊗ₘ g) (tensorator k X Y (coord k X a ⊗ₜ[k] coord k Y b))
    rw [map_coord, map_coord, tensorator_coord, tensorator_coord, map_coord,
      Category.assoc, tensorHom_comp_tensorHom])
  (associativity := by
    intro X Y Z
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro p q r
    obtain ⟨a,rfl⟩ := (coord k X).surjective p
    obtain ⟨b,rfl⟩ := (coord k Y).surjective q
    obtain ⟨c,rfl⟩ := (coord k Z).surjective r
    change (functor k).map (α_ X Y Z).hom
        (tensorator k (X ⊗ Y) Z
          (tensorator k X Y (coord k X a ⊗ₜ[k] coord k Y b) ⊗ₜ[k] coord k Z c)) =
      tensorator k X (Y ⊗ Z)
        (coord k X a ⊗ₜ[k] tensorator k Y Z (coord k Y b ⊗ₜ[k] coord k Z c))
    rw [tensorator_coord, tensorator_coord, map_coord, tensorator_coord, tensorator_coord]
    let T := coyoneda.obj (op (𝟙_ C))
    have h := congrArg (fun t : (T.obj X ⊗ T.obj Y) ⊗ T.obj Z ⟶ T.obj (X ⊗ (Y ⊗ Z)) =>
      t ((a,b),c)) (Functor.LaxMonoidal.associativity T X Y Z)
    exact congrArg (coord k (X ⊗ (Y ⊗ Z))) h)
  (left_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r p
    obtain ⟨a,rfl⟩ := (coord k X).surjective p
    change (r : k) • coord k X a =
      (functor k).map (λ_ X).hom (tensorator k (𝟙_ C) X (unitMap k r ⊗ₜ[k] coord k X a))
    rw [unitMap_apply, tensorator_coord, map_coord]
    simp [tensorHom_def, Linear.smul_comp, Linear.comp_smul])
  (right_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p r
    obtain ⟨a,rfl⟩ := (coord k X).surjective p
    change (r : k) • coord k X a =
      (functor k).map (ρ_ X).hom (tensorator k X (𝟙_ C) (coord k X a ⊗ₜ[k] unitMap k r))
    rw [unitMap_apply, tensorator_coord, map_coord]
    simp [tensorHom_def, Linear.smul_comp, Linear.comp_smul, unitors_inv_equal])

instance [BraidedCategory C] : (functor (C := C) k).LaxBraided where
  braided X Y := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p q
    obtain ⟨a,rfl⟩ := (coord k X).surjective p
    obtain ⟨b,rfl⟩ := (coord k Y).surjective q
    change (functor k).map (β_ X Y).hom (tensorator k X Y (coord k X a ⊗ₜ[k] coord k Y b)) =
      tensorator k Y X (coord k Y b ⊗ₜ[k] coord k X a)
    rw [tensorator_coord, map_coord, tensorator_coord, Category.assoc, braiding_naturality,
      braiding_tensorUnit_left, ← unitors_inv_equal]
    simp

/-- The coordinate model has finite-dimensional values in the universe of `k`. -/
instance finite (X : C) : Module.Finite k ((functor k).obj X) :=
  inferInstanceAs (Module.Finite k (Fin (Module.finrank k (𝟙_ C ⟶ X)) → k))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- When the unit is scalar, its coordinate space is canonically the field. -/
theorem isIso_unitMap (scalar : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    IsIso (unitMap (C := C) k) := by
  let e := ((AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) scalar).toLinearEquiv ≪≫ₗ
    End.linearEquiv ≪≫ₗ coord k (𝟙_ C)).toModuleIso
  exact e.isIso_hom

open Limits

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- When every object is a finite sum of units, maps from the unit detect all maps. -/
theorem faithful [HasFiniteBiproducts C] (units : ∀ X : C, IsSumOfTensorUnits X) :
    (functor (C := C) k).Faithful where
  map_injective {X Y} f g eq := by
    have point (p : 𝟙_ C ⟶ X) : p ≫ f = p ≫ g := by
      apply (coord k Y).injective
      rw [← map_coord, ← map_coord, eq]
    obtain ⟨n,⟨e⟩⟩ := units X
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc, ← Category.assoc, point]

end CatLib.UnitHom.Small
