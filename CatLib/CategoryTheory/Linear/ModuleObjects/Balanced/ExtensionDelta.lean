/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:08:42 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Extension
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Forget


/-! # The left adjoint comparison on pairs of free generators
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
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

open CategoryTheory.Functor.OplaxMonoidal

variable (k K C) in
@[instance_reducible] def extensionOplax : (extension k K C).OplaxMonoidal :=
  (adj k K C).leftAdjointOplaxMonoidal

attribute [local instance] extensionOplax
variable (k K)

@[reassoc] theorem gen_delta (X Y : C) :
    gen k K (X ⊗ Y) ≫ hom (δ (extension k K C) X Y) =
      (gen k K X ⊗ₘ gen k K Y) ≫ q (free X) (free Y) := by
  have e := (adj k K C).unit_app_tensor_comp_map_δ X Y
  rw [unit_eq, unit_eq, unit_eq] at e
  exact e

theorem eta_eq : η (extension k K C) = 𝟙 (𝟙_ (ModuleObjects k K C)) := by
  apply free_ext
  have e := (adj k K C).unit_app_unit_comp_map_η
  rw [unit_eq] at e
  exact e.trans (comp_id _).symm

@[reassoc] theorem ι_delta (X Y : C) (a : K) :
    (p k K).ι (X ⊗ Y) a ≫ hom (δ (extension k K C) X Y) =
      X ◁ (p k K).ι Y a ≫ leftGen X (free Y) := by
  rw [← gen_ρ, gen_delta_assoc, q_smul', tensorHom_comp_whiskerLeft_assoc]
  change (gen k K X ⊗ₘ (gen k K Y ≫ ((free Y).ρ a).asHom)) ≫ _ = _
  rw [gen_act, tensorHom_def'_assoc, leftGen]

def underlyingDelta (X Y : C) :
    (free (k := k) (K := K) (X ⊗ Y)).obj ≅ (tensor (free (k := k) (K := K) X) (free Y)).obj :=
  (p k K).mapIso (tensorLeft X) Y ≪≫ freeLeft X (free Y)

theorem delta_eq (X Y : C) :
    hom (δ (extension k K C) X Y) = (underlyingDelta k K X Y).hom := by
  apply (p k K).hom_ext
  intro a
  rw [ι_delta]
  exact ((p k K).ι_mapIso_assoc (tensorLeft X) Y a (leftGen X (free Y))).symm

theorem delta_iso (X Y : C) : IsIso (δ (extension k K C) X Y) := by
  let i := isoOfUnderlying (M := free (X ⊗ Y)) (N := tensor (free X) (free Y))
    (underlyingDelta k K X Y) (by
      rw [← delta_eq]
      exact comm _)
  have e : δ (extension k K C) X Y = i.hom := ext (delta_eq k K X Y)
  rw [e]
  infer_instance

end CatLib.ModuleObjects.Balanced
