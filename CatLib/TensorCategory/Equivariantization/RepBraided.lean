/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:48:53 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepTensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The braided representation functor of an equivariantization

For any linear tensor action on an additive monoidal category, the canonical
functor `Repₖ(G) ⥤ Z(Cᴳ)` is braided monoidal. Its associated `RepFrame`
gives the canonical comparison with any other model.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RegularRep
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] (C : Type*) [Category* C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]
    [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k]

local notation "E" => EquivariantObject G C
local notation "U" => (𝟙_ C)
local notation "I" => (𝟙_ E)
local notation "P" V => FiniteCopower.obj k V (𝟙_ C)
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

local notation "T" => (𝟙_ (FDRep k G))

omit [CategoricalGroupAction G C] [MonoidalGroupAction G C] [∀ g : G, (act C g).Additive]
  [∀ g : G, (act C g).Linear k] in
@[reassoc] theorem ι_pure (V W : FDRep k G) (v : V) (w : W) :
    ((j V) v ⊗ₘ (j W) w) ≫ (tensorBase C V W).hom =
      (λ_ (U)).hom ≫ (j (V ⊗ W : FDRep k G)) (v ⊗ₜ[k] w) :=
  ι_tensorBase C V W v w

variable (k G)

theorem naturalLeft {V W : FDRep k G} (f : V ⟶ W) (Z : FDRep k G) :
    (functor k G C).map f ▷ (functor k G C).obj Z ≫ (tensorIso C W Z).hom =
      (tensorIso C V Z).hom ≫ (functor k G C).map (f ▷ Z) := by
  apply Center.ext
  apply Hom.ext
  change (onMap C f ⊗ₘ 𝟙 (P Z)) ≫ (tensorBase C W Z).hom =
    (tensorBase C V Z).hom ≫ onMap C (f ▷ Z)
  rw [tensorHom_id]
  apply FiniteCopower.tensor_ext k V Z (U) (U)
  intro v z
  rw [tensorHom_comp_whiskerRight_assoc, ι_onMap, ι_pure,
    ι_pure_assoc, ι_onMap]
  rfl

theorem naturalRight {V W : FDRep k G} (Z : FDRep k G) (f : V ⟶ W) :
    (functor k G C).obj Z ◁ (functor k G C).map f ≫ (tensorIso C Z W).hom =
      (tensorIso C Z V).hom ≫ (functor k G C).map (Z ◁ f) := by
  apply Center.ext
  apply Hom.ext
  change (𝟙 (P Z) ⊗ₘ onMap C f) ≫ (tensorBase C Z W).hom =
    (tensorBase C Z V).hom ≫ onMap C (Z ◁ f)
  rw [id_tensorHom]
  apply FiniteCopower.tensor_ext k Z V (U) (U)
  intro z v
  rw [tensorHom_comp_whiskerLeft_assoc, ι_onMap, ι_pure,
    ι_pure_assoc, ι_onMap]
  rfl

theorem associative (V W Z : FDRep k G) :
    (tensorIso C V W).hom ▷ (functor k G C).obj Z ≫ (tensorIso C (V ⊗ W) Z).hom ≫
      (functor k G C).map (α_ V W Z).hom =
      (α_ ((functor k G C).obj V) ((functor k G C).obj W) ((functor k G C).obj Z)).hom ≫
        (functor k G C).obj V ◁ (tensorIso C W Z).hom ≫ (tensorIso C V (W ⊗ Z)).hom := by
  apply Center.ext
  apply Hom.ext
  change ((tensorBase C V W).hom ⊗ₘ 𝟙 (P Z)) ≫ (tensorBase C (V ⊗ W) Z).hom ≫
    onMap C (α_ V W Z).hom = (α_ (P V) (P W) (P Z)).hom ≫
    (𝟙 (P V) ⊗ₘ (tensorBase C W Z).hom) ≫ (tensorBase C V (W ⊗ Z)).hom
  rw [id_tensorHom, tensorHom_id]
  apply FiniteCopower.map_tensor_ext k V W (U) (U) (tensorRight (P Z))
  intro v w
  apply FiniteCopower.hom_ext_left k Z (U) ((U) ⊗ (U))
  intro z
  erw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
  rw [tensorHom_comp_whiskerRight_assoc, ι_pure, ← whiskerRight_comp_tensorHom_assoc,
    ι_pure_assoc, ι_onMap, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
    ι_pure, ← whiskerLeft_comp_tensorHom_assoc, ι_pure]
  monoidal

theorem leftUnit (V : FDRep k G) :
    (λ_ ((functor k G C).obj V)).hom = (unitIso k G C).hom ▷ (functor k G C).obj V ≫
      (tensorIso C (T) V).hom ≫ (functor k G C).map (λ_ V).hom := by
  apply Center.ext
  apply Hom.ext
  change (λ_ (P V)).hom = ((j (T)) (1 : k) ⊗ₘ 𝟙 (P V)) ≫ (tensorBase C (T) V).hom ≫
    onMap C (λ_ V).hom
  rw [tensorHom_id]
  apply FiniteCopower.hom_ext_left k V (U) (U)
  intro v
  rw [leftUnitor_naturality, ← tensorHom_def'_assoc, ι_pure_assoc, ι_onMap]
  change _ = (λ_ (U)).hom ≫ (j V) ((1 : k) • v)
  rw [one_smul]

theorem rightUnit (V : FDRep k G) :
    (ρ_ ((functor k G C).obj V)).hom = (functor k G C).obj V ◁ (unitIso k G C).hom ≫
      (tensorIso C V (T)).hom ≫ (functor k G C).map (ρ_ V).hom := by
  apply Center.ext
  apply Hom.ext
  change (ρ_ (P V)).hom = (𝟙 (P V) ⊗ₘ (j (T)) (1 : k)) ≫ (tensorBase C V (T)).hom ≫
    onMap C (ρ_ V).hom
  rw [id_tensorHom]
  apply FiniteCopower.hom_ext_right k V (U) (U)
  intro v
  rw [rightUnitor_naturality, ← tensorHom_def_assoc, ι_pure_assoc, ι_onMap]
  change _ = (λ_ (U)).hom ≫ (j V) ((1 : k) • v)
  rw [one_smul]
  monoidal

/-- Coherence of the tensorator follows from the unitors on pure columns. -/
instance functorMonoidal : (functor k G C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := unitIso k G C
  μIso := tensorIso C
  μIso_hom_natural_left := naturalLeft k G C
  μIso_hom_natural_right := naturalRight k G C
  associativity := associative k G C
  left_unitality := leftUnit k G C
  right_unitality := rightUnit k G C }

/-- The ordinary flip `v ⊗ w ↦ w ⊗ v` is carried to the center braiding. -/
instance functorBraided : (functor k G C).Braided where
  braided V W := by
    apply Center.ext
    apply Hom.ext
    change (tensorBase C V W).hom ≫ onMap C (β_ V W).hom =
      (FiniteCopower.unitCrossing k V (P W)).hom ≫ (tensorBase C W V).hom
    apply FiniteCopower.tensor_ext k V W (U) (U)
    intro v w
    rw [ι_pure_assoc, ι_onMap, tensorHom_def', Category.assoc, FiniteCopower.ι_unitCrossing_assoc,
      leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← tensorHom_def_assoc, ι_pure]
    rw [unitors_equal, Iso.hom_inv_id_assoc]
    rfl

/-- The canonical columns, projections, equivariance and crossing of `V ⊙ 𝟙`. -/
def frame : RepFrame (functor k G C) where
  ι V := j V
  π V := FiniteCopower.π k V (U)
  pair V := FiniteCopower.pair k V (U)
  total V {_} b := FiniteCopower.total k V (U) b
  action V := translate_ι C V
  naturality f := ι_onMap C f
  unit := rfl
  tensor V W v w := by
    change (λ_ (U)).inv ≫ ((j V) v ⊗ₘ (j W) w) ≫ (tensorBase C V W).hom = _
    rw [ι_pure, Iso.inv_hom_id_assoc]
    rfl
  central := ι_crossing C


end CatLib.EquivariantObject.RegularRep
