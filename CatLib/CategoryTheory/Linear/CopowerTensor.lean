/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:38:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.FiniteCopower
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of finite copowers

The canonical isomorphism `(V ⊙ X) ⊗ (W ⊙ Y) ≅ (V ⊗ W) ⊙ (X ⊗ Y)`
carries the pair of columns for `v,w` to that for `v ⊗ₜ w`. No
braiding of the ambient category is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteCopower
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
  (V W : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W] (X Y : C)

/-- Columns in the first tensor factor are jointly epic. -/
theorem hom_ext_right {Z : C} {f g : obj k V X ⊗ Y ⟶ Z}
    (h : ∀ v : V, ι k V X v ▷ Y ≫ f = ι k V X v ▷ Y ≫ g) : f = g :=
  map_hom_ext k V X (tensorRight Y) h

/-- Columns in the second tensor factor are jointly epic. -/
theorem hom_ext_left {Z : C} {f g : Y ⊗ obj k V X ⟶ Z}
    (h : ∀ v : V, Y ◁ ι k V X v ≫ f = Y ◁ ι k V X v ≫ g) : f = g :=
  map_hom_ext k V X (tensorLeft Y) h

/-- Pairs of columns detect maps out of the tensor product. -/
theorem tensor_ext {Z : C} {f g : obj k V X ⊗ obj k W Y ⟶ Z}
    (h : ∀ (v : V) (w : W), (ι k V X v ⊗ₘ ι k W Y w) ≫ f = (ι k V X v ⊗ₘ ι k W Y w) ≫ g) :
    f = g := by
  apply hom_ext_right k V X _
  intro v
  apply hom_ext_left k W Y X
  intro w
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_def']
  exact h v w

/-- An additive functor preserves the joint epimorphy of pairs of columns. -/
theorem map_tensor_ext {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {Z : D} {f g : F.obj (obj k V X ⊗ obj k W Y) ⟶ Z}
    (h : ∀ (v : V) (w : W), F.map (ι k V X v ⊗ₘ ι k W Y w) ≫ f =
      F.map (ι k V X v ⊗ₘ ι k W Y w) ≫ g) : f = g := by
  apply map_hom_ext k V X (tensorRight (obj k W Y) ⋙ F)
  intro v
  apply map_hom_ext k W Y (tensorLeft X ⋙ F)
  intro w
  specialize h v w
  rw [tensorHom_def', F.map_comp, Category.assoc, Category.assoc] at h
  exact h

variable [MonoidalLinear k C]

/-- Interchange a sum of copies of the unit with any object by the two unitors. -/
def unitCrossing (Y : C) : obj k V (𝟙_ C) ⊗ Y ≅ Y ⊗ obj k V (𝟙_ C) :=
  mapIso k V (𝟙_ C) (tensorRight Y) (λ_ Y) (LinearEquiv.refl k V) ≪≫
    (mapIso k V (𝟙_ C) (tensorLeft Y) (ρ_ Y) (LinearEquiv.refl k V)).symm

@[reassoc] theorem ι_unitCrossing (v : V) :
    ι k V (𝟙_ C) v ▷ Y ≫ (unitCrossing k V Y).hom =
      (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ι k V (𝟙_ C) v := by
  unfold unitCrossing
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  erw [map_ι_mapIso_hom k V (𝟙_ C) (tensorRight Y) (λ_ Y) (LinearEquiv.refl k V) v,
    Category.assoc, Category.assoc, map_ι_mapIso_hom k V (𝟙_ C) (tensorLeft Y) (ρ_ Y)
      (LinearEquiv.refl k V) v,
    Iso.inv_hom_id_assoc]

/-- Descending bilinear data on a pair of generators produces a map from the tensor product. -/
def desc₂ {Z : C} (b : V →ₗ[k] W →ₗ[k] (X ⊗ Y ⟶ Z)) : obj k V X ⊗ obj k W Y ⟶ Z :=
  mapDesc k V X (tensorRight (obj k W Y)) {
    toFun v := mapDesc k W Y (tensorLeft X) (b v)
    map_add' v v' := by
      apply map_hom_ext k W Y (tensorLeft X)
      intro w
      rw [Preadditive.comp_add, map_ι_mapDesc, map_ι_mapDesc, map_ι_mapDesc, map_add]
      rfl
    map_smul' r v := by
      apply map_hom_ext k W Y (tensorLeft X)
      intro w
      rw [RingHom.id_apply, Linear.comp_smul, map_ι_mapDesc, map_ι_mapDesc, map_smul]
      rfl }

@[reassoc] theorem ι_desc₂ {Z : C} (b : V →ₗ[k] W →ₗ[k] (X ⊗ Y ⟶ Z)) (v : V) (w : W) :
    (ι k V X v ⊗ₘ ι k W Y w) ≫ desc₂ k V W X Y b = b v w := by
  rw [tensorHom_def', Category.assoc]
  unfold desc₂
  erw [map_ι_mapDesc k V X (tensorRight (obj k W Y))]
  exact map_ι_mapDesc k W Y (tensorLeft X) (b v) w

/-- The linear family of paired columns indexed by the vector-space tensor product. -/
def tensorColumn {Z : C} (p : Z ⟶ X ⊗ Y) :
    V ⊗[k] W →ₗ[k] (Z ⟶ obj k V X ⊗ obj k W Y) :=
  TensorProduct.lift {
    toFun v := {
      toFun w := p ≫ (ι k V X v ⊗ₘ ι k W Y w)
      map_add' w w' := by simp [tensorHom_def, Preadditive.comp_add]
      map_smul' r w := by simp [tensorHom_def, Linear.comp_smul] }
    map_add' v v' := by
      ext w
      simp [tensorHom_def', Preadditive.comp_add]
    map_smul' r v := by
      ext w
      simp [tensorHom_def', Linear.comp_smul] }

@[simp] theorem tensorColumn_tmul {Z : C} (p : Z ⟶ X ⊗ Y) (v : V) (w : W) :
    tensorColumn k V W X Y p (v ⊗ₜ[k] w) = p ≫ (ι k V X v ⊗ₘ ι k W Y w) := rfl

/-- Pair columns over an identification `u : X ⊗ Y ≅ Z` of the generators. -/
def pairMap {Z : C} (u : X ⊗ Y ≅ Z) : obj k V X ⊗ obj k W Y ⟶ obj k (V ⊗[k] W) Z :=
  desc₂ k V W X Y {
    toFun v := {
      toFun w := u.hom ≫ ι k (V ⊗[k] W) Z (v ⊗ₜ[k] w)
      map_add' w w' := by simp [TensorProduct.tmul_add, Preadditive.comp_add]
      map_smul' r w := by simp [TensorProduct.tmul_smul, Linear.comp_smul] }
    map_add' v v' := by
      ext w
      simp [TensorProduct.add_tmul, Preadditive.comp_add]
    map_smul' r v := by
      apply LinearMap.ext
      intro w
      change u.hom ≫ ι k (V ⊗[k] W) Z ((r • v) ⊗ₜ[k] w) =
        r • u.hom ≫ ι k (V ⊗[k] W) Z (v ⊗ₜ[k] w)
      rw [← TensorProduct.smul_tmul' r v w, map_smul, Linear.comp_smul] }

@[reassoc] theorem ι_pairMap {Z : C} (u : X ⊗ Y ≅ Z) (v : V) (w : W) :
    (ι k V X v ⊗ₘ ι k W Y w) ≫ pairMap k V W X Y u =
      u.hom ≫ ι k (V ⊗[k] W) Z (v ⊗ₜ[k] w) := ι_desc₂ k V W X Y _ v w

/-- The interchange `V ⊙ X ⊗ W ⊙ Y ≅ (V ⊗ W) ⊙ Z` attached to `u : X ⊗ Y ≅ Z`. -/
def tensorIso {Z : C} (u : X ⊗ Y ≅ Z) : obj k V X ⊗ obj k W Y ≅ obj k (V ⊗[k] W) Z where
  hom := pairMap k V W X Y u
  inv := desc k (tensorColumn k V W X Y u.inv)
  hom_inv_id := by
    apply tensor_ext k V W X Y
    intro v w
    rw [ι_pairMap_assoc, ι_desc, tensorColumn_tmul, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply hom_ext k
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      rw [ι_desc_assoc, tensorColumn_tmul, Category.assoc, ι_pairMap,
        Iso.inv_hom_id_assoc, Category.comp_id]
    | add x y hx hy => rw [map_add, Preadditive.add_comp, Preadditive.add_comp, hx, hy]

end CatLib.FiniteCopower
