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
  NatIso.ofComponents (imageIso F P) (by
    intro Y Z f
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (π (FP) ((J).obj Y))).mp
    change _ ≫ ((tensorByBimodule (FP)).map ((J).map f)).f ≫ (imageIso F P Z).hom.f =
      _ ≫ (imageIso F P Y).hom.f ≫ F.map ((tensorByBimodule P).map f).f
    rw [π_map_assoc,π_imageIso,π_imageIso_assoc,← F.map_comp,π_map,F.map_comp]
    exact μ_natural_left_assoc F f.f P.X _)

/-- Naturality in the bimodule. -/
theorem image_naturality {Q : Bimod A B} (b : P ⟶ Q) (Y : RightModules A.X) :
    mapApp ((Bimodule.map F A B).map b) ((J).obj Y) ≫ (imageIso F Q Y).hom =
    (imageIso F P Y).hom ≫ (K).map (mapApp b Y) := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (π (FP) ((J).obj Y))).mp
  change _ ≫ (mapApp _ _).f ≫ (imageIso F Q Y).hom.f =
    _ ≫ (imageIso F P Y).hom.f ≫ F.map (mapApp b Y).f
  erw [π_mapApp_assoc,π_imageIso,π_imageIso_assoc,← F.map_comp,π_mapApp,F.map_comp]
  exact μ_natural_right_assoc F Y.A b.hom _

end CatLib.tensorByBimodule
