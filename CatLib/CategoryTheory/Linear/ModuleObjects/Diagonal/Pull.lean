/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:52:18 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Linear
public import Mathlib.RingTheory.Bialgebra.Hom


/-! # Restriction along a bialgebra homomorphism
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Ring H] [Bialgebra k H]
open Coalgebra
variable {G : Type*} [Ring G] [Bialgebra k G] (C) (f : G →ₐc[k] H)

/-- The functor in the general form of Proposition 7. -/
def pull : ModuleObjects k H C ⥤ ModuleObjects k G C := restrict C f.toAlgHom

instance : (pull C f).Faithful := inferInstanceAs (restrict C f.toAlgHom).Faithful
instance : (pull C f).Additive := inferInstanceAs (restrict C f.toAlgHom).Additive
instance : (pull C f).Linear k := inferInstanceAs ((restrict C f.toAlgHom).Linear k)

variable {C}

theorem pull_tensor (X Y : ModuleObjects k H C) (a : G) :
    ((((pull C f).obj X ⊗ (pull C f).obj Y)).ρ a).asHom = ((X ⊗ Y).ρ (f a)).asHom := by
  change ((external ((restrict C f.toAlgHom).obj X) ((restrict C f.toAlgHom).obj Y)).ρ
    (comul (R := k) a)).asHom = ((external X Y).ρ (comul (R := k) (f a))).asHom
  rw [external_restrict, ← CoalgHomClass.map_comp_comul_apply f a]
  rfl

def pullTensor (X Y : ModuleObjects k H C) :
    (pull C f).obj X ⊗ (pull C f).obj Y ≅ (pull C f).obj (X ⊗ Y) :=
  isoOfUnderlying (Iso.refl (X.obj ⊗ Y.obj)) (fun a => by
    erw [Iso.refl_hom, id_comp, comp_id, pull_tensor]
    rfl)

variable (C) in
def pullUnit : 𝟙_ _ ≅ (pull C f).obj (𝟙_ _) :=
  isoOfUnderlying (Iso.refl (𝟙_ C)) (fun a => by
    erw [Iso.refl_hom, id_comp, comp_id]
    exact congrArg (fun r => ((base k C).ρ r).asHom)
      (CoalgHomClass.counit_comp_apply f a).symm)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp] theorem pull_map {X Y : ModuleObjects k H C} (g : X ⟶ Y) :
    hom ((pull C f).map g) = hom g := rfl

@[simp] theorem pullTensor_hom (X Y : ModuleObjects k H C) :
    hom (pullTensor f X Y).hom = 𝟙 (X.obj ⊗ Y.obj) := rfl

variable (C) in
@[simp] theorem pullUnit_hom : hom (pullUnit C f).hom = 𝟙 (𝟙_ C) := rfl

variable (C)

/-- Restriction preserves the monoidal product with identity comparison on carriers. -/
def pullCore : (pull C f).CoreMonoidal where
  εIso := pullUnit C f
  μIso := pullTensor f
  μIso_hom_natural_left g X := by
    apply ext
    simp only [hom_comp, hom_right, pullTensor_hom, pull_map]
    erw [id_comp, comp_id]
    rfl
  μIso_hom_natural_right X g := by
    apply ext
    simp only [hom_comp, hom_left, pullTensor_hom, pull_map]
    erw [id_comp, comp_id]
    rfl
  associativity X Y Z := by
    apply ext
    simp only [hom_comp, hom_left, hom_right, pullTensor_hom, pull_map]
    erw [id_whiskerRight, whiskerLeft_id, id_comp, id_comp, id_comp, comp_id]
    rfl
  left_unitality X := by
    apply ext
    simp only [hom_comp, hom_right, pullUnit_hom, pullTensor_hom]
    erw [id_whiskerRight]
    erw [id_comp, id_comp]
    rfl
  right_unitality X := by
    apply ext
    simp only [hom_comp, hom_left, pullUnit_hom, pullTensor_hom]
    erw [whiskerLeft_id]
    erw [id_comp, id_comp]
    rfl

scoped instance pullMonoidal : (pull C f).Monoidal := (pullCore C f).toMonoidal

theorem pull_μ (X Y : ModuleObjects k H C) :
    hom (CategoryTheory.Functor.LaxMonoidal.μ (pull C f) X Y) = 𝟙 (X.obj ⊗ Y.obj) := rfl

theorem pull_ε : hom (CategoryTheory.Functor.LaxMonoidal.ε (pull C f)) = 𝟙 (𝟙_ C) := rfl

end CatLib.ModuleObjects.Diagonal
