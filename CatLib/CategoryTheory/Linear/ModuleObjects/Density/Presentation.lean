/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:18:38 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Extension
public import CatLib.CategoryTheory.Linear.ModuleObjects.Colimit
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers


/-! # The canonical coequalizer of free module objects
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable {M N : ModuleObjects k K C}

/-- The action map on the free module of the underlying object. -/
def π (M : ModuleObjects k K C) : free M.obj ⟶ M := (p k K).induce (𝟙 M.obj)

@[reassoc] theorem gen_π (M : ModuleObjects k K C) :
    gen k K M.obj ≫ hom (π M) = 𝟙 M.obj := (p k K).ι_one_induce (M := M) (𝟙 _)

@[reassoc] theorem natural (f : M ⟶ N) :
    (extension k K C).map (hom f) ≫ π N = π M ≫ f := by
  apply free_ext
  rw [hom_comp, hom_comp, gen_map_assoc, gen_π, gen_π_assoc, comp_id]

variable (M)

def split : IsSplitCoequalizer (hom ((extension k K C).map (hom (π M))))
    (hom (π (free M.obj))) (hom (π M)) where
  rightSection := gen k K M.obj
  leftSection := gen k K (free (k := k) (K := K) M.obj).obj
  condition := congrArg hom (natural (π M))
  rightSection_π := gen_π M
  leftSection_bottom := gen_π _
  leftSection_top := gen_map k K _

def presentation : IsColimit (Cofork.ofπ (π M) (natural (π M))) :=
  isColimitOfIsColimitCoforkMap (forget k K C) _ (split M).isCoequalizer

variable {D : Type*} [Category* D] (H : ModuleObjects k K C ⥤ D)
  [PreservesFiniteColimits H]

def image : IsColimit (Cofork.ofπ (H.map (π M)) (show
    H.map ((extension k K C).map (hom (π M))) ≫ H.map (π M) =
      H.map (π (free M.obj)) ≫ H.map (π M) by
    rw [← H.map_comp, natural, H.map_comp])) :=
  isColimitCoforkMapOfIsColimit H _ (presentation M)

instance epi : Epi (H.map (π M)) := Cofork.IsColimit.epi (image M H)

end CatLib.ModuleObjects.Density
