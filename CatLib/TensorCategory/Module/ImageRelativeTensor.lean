/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:20:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleBaseChange
public import CatLib.TensorCategory.Module.BimoduleFunctorCategory
public import CatLib.TensorCategory.Module.TransportActions
public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # Base change of relative tensor products on modules -/

@[expose] public section
noncomputable section
namespace CatLib.tensorByBimodule
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Bimodule
set_option maxRecDepth 4000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
section Lax
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] {A B : Mon C} (P : Bimod A B)
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "J" => RightModules.laxImage F A
local notation "K" => RightModules.laxImage F B
local notation "FP" => Bimodule.mapObj F P

/-- On right modules the canonical comparison is induced by the
bimodule comparison. The left action by the tensor unit is forgotten. -/
def imageHom (Y : RightModules A.X) :
    (tensorByBimodule (FP)).obj ((J).obj Y) ⟶ (K).obj ((tensorByBimodule P).obj Y) :=
  let h := imageTensorHom F ((RightModules.toUnitBimod A).obj Y) P
  ⟨h.hom, h.right_act_hom.symm⟩

@[reassoc] theorem π_imageHom (Y : RightModules A.X) :
    π (FP) ((J).obj Y) ≫ (imageHom F P Y).f = μ F Y.A P.X ≫ F.map (π P Y) :=
  projection_imageTensorCarrier F ((RightModules.toUnitBimod A).obj Y) P

/-- Naturality in the right module, for general lax monoidal base change. -/
def imageComparison :
    (J) ⋙ tensorByBimodule (FP) ⟶ tensorByBimodule P ⋙ (K) where
  app := imageHom F P
  naturality := by
    intro Y Z f
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (π (FP) ((J).obj Y))).mp
    change _ ≫ ((tensorByBimodule (FP)).map ((J).map f)).f ≫ (imageHom F P Z).f =
      _ ≫ (imageHom F P Y).f ≫ F.map ((tensorByBimodule P).map f).f
    rw [π_map_assoc,π_imageHom,π_imageHom_assoc,← F.map_comp,π_map,F.map_comp]
    exact μ_natural_left_assoc F f.f P.X _

/-- Naturality in the bimodule. -/
theorem image_naturality {Q : Bimod A B} (b : P ⟶ Q) (Y : RightModules A.X) :
    mapApp ((Bimodule.map F A B).map b) ((J).obj Y) ≫ (imageHom F Q Y) =
    (imageHom F P Y) ≫ (K).map (mapApp b Y) := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (π (FP) ((J).obj Y))).mp
  change _ ≫ (mapApp _ _).f ≫ (imageHom F Q Y).f =
    _ ≫ (imageHom F P Y).f ≫ F.map (mapApp b Y).f
  erw [π_mapApp_assoc,π_imageHom,π_imageHom_assoc,← F.map_comp,π_mapApp,F.map_comp]
  exact μ_natural_right_assoc F Y.A b.hom _

end Lax

section Strong
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {A B : Mon C} (P : Bimod A B)
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]

local notation "J" => RightModules.laxImage F A
local notation "K" => RightModules.laxImage F B
local notation "FP" => Bimodule.mapObj F P

/-- The bimodule comparison also identifies the right module structures. -/
def imageIso (Y : RightModules A.X) :
    (tensorByBimodule (FP)).obj ((J).obj Y) ≅ (K).obj ((tensorByBimodule P).obj Y) :=
  rightIso (imageTensorIso F ((RightModules.toUnitBimod A).obj Y) P)

@[reassoc] theorem π_imageIso (Y : RightModules A.X) :
    π (FP) ((J).obj Y) ≫ (imageIso F P Y).hom.f = μ F Y.A P.X ≫ F.map (π P Y) :=
  projection_imageTensorCarrierIso F ((RightModules.toUnitBimod A).obj Y) P

/-- The comparison is natural in the module. -/
def imageTensor :
    (J) ⋙ tensorByBimodule (FP) ≅ tensorByBimodule P ⋙ (K) :=
  NatIso.ofComponents (imageIso F P) (fun f => (imageComparison F P).naturality f)

end Strong

end CatLib.tensorByBimodule
