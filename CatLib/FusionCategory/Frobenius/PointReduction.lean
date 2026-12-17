/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:03:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RingExtension

/-! # The monoidal functor of reduction to a rational point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RingExtension
open CategoryTheory MonoidalCategory LinearTensorProduct
open scoped TensorProduct ScalarExtension
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linear monoidalLinear

variable {k : Type*} [Field k] {L : Type*} [CommRing L] [Algebra k L]
    (C : Type*) [Category* C] [Preadditive C] [Linear k C] (φ : L →ₐ[k] k)
local notation "D" => ScalarExtension k L C

variable {C} in
/-- Evaluate the coefficient of each pure tensor at the given point. -/
def specialize (X Y : D) : (X ⟶ Y) →ₗ[k] (X.right ⟶ Y.right) :=
  (TensorProduct.lid k _).toLinearMap.comp (TensorProduct.map φ.toLinearMap LinearMap.id)

variable {C} in
@[simp] theorem specialize_pure {X Y : D} (a : L) (f : X.right ⟶ Y.right) :
    specialize φ X Y (pure a f) = φ a • f := rfl

/-- Coefficient reduction on the scalar extension. -/
def reduce : D ⥤ C where
  obj X := X.right
  map {X Y} := specialize φ X Y
  map_id X := by rw [id_eq_pure]; change φ 1 • 𝟙 X.right = _; rw [map_one, one_smul]
  map_comp f g := by
    induction f using hom_induction with
    | add f g hf hg => rw [Preadditive.add_comp, map_add, hf, hg, map_add, Preadditive.add_comp]
    | tmul a f =>
      induction g using hom_induction with
      | add g h hg hh => rw [Preadditive.comp_add, map_add, hg, hh, map_add, Preadditive.comp_add]
      | tmul b g =>
        change φ (b * a) • (f ≫ g) = (φ a • f) ≫ (φ b • g)
        rw [map_mul, Linear.comp_smul, Linear.smul_comp, mul_smul]

instance : (reduce C φ).Additive where
  map_add := map_add _ _ _

variable {C}

@[simp] theorem reduce_pure {X Y : D} (a : L) (f : X.right ⟶ Y.right) :
    (reduce C φ).map (pure (X := X) (Y := Y) a f) = φ a • f := rfl

theorem reduce_smul {X Y : D} (a : L) (f : X ⟶ Y) :
    (reduce C φ).map (a • f) = φ a • (reduce C φ).map f := by
  induction f using hom_induction with
  | add f g hf hg => rw [smul_add, Functor.map_add, hf, hg, Functor.map_add, smul_add]
  | tmul b f =>
    change φ (a * b) • f = φ a • φ b • f
    rw [map_mul, mul_smul]

variable (C) [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

instance : (reduce C φ).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => Iso.refl _
  μIso_hom_natural_left := fun f Y => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    induction f using hom_induction with
    | add f g hf hg =>
      simp only [MonoidalPreadditive.add_whiskerRight, Functor.map_add, hf, hg]
    | tmul a f =>
      change (φ a • f) ▷ Y.right = φ (a * 1) • (f ⊗ₘ 𝟙 Y.right)
      simp
  μIso_hom_natural_right := fun X f => by
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    induction f using hom_induction with
    | add f g hf hg =>
      simp only [MonoidalPreadditive.whiskerLeft_add, Functor.map_add, hf, hg]
    | tmul a f =>
      change X.right ◁ (φ a • f) = φ (1 * a) • (𝟙 X.right ⊗ₘ f)
      simp
  associativity := fun X Y Z => by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    change φ 1 • (α_ X.right Y.right Z.right).hom = (α_ X.right Y.right Z.right).hom
    rw [map_one, one_smul]
  left_unitality := fun X => by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    change (λ_ X.right).hom = φ 1 • (λ_ X.right).hom
    rw [map_one, one_smul]
  right_unitality := fun X => by
    simp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    change (ρ_ X.right).hom = φ 1 • (ρ_ X.right).hom
    rw [map_one, one_smul] }

end CatLib.Frobenius.RingExtension
