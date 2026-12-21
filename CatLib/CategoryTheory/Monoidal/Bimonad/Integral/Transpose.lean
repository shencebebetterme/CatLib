/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:37:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Duality

/-! # Dual Hopf modules -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]


theorem delta : LeftModule.Δ T = coaction T (𝟙_ C) := by
  unfold LeftModule.Δ coaction
  rw [unitors_inv_equal]

abbrev leftMap {M N : LeftModule T} (f : M ⟶ N) :
    LeftModule.algebra T M ⟶ LeftModule.algebra T N :=
  @RightModule.Hom.map C _ (tensorReversal C) T (cop T) M N f

def leftHom {M N : LeftModule T} (f : LeftModule.algebra T M ⟶ LeftModule.algebra T N)
    (e : f ≫ LeftModule.ρ T N = LeftModule.ρ T M ≫ T.free.obj (𝟙_ C) ◁ f) :
    M ⟶ N := @RightModule.Hom.mk C _ (tensorReversal C) T (cop T) M N f e

theorem left_colinear {M N : LeftModule T} (f : M ⟶ N) :
    leftMap f ≫ LeftModule.ρ T N = LeftModule.ρ T M ≫ T.free.obj (𝟙_ C) ◁ leftMap f :=
  @RightModule.Hom.colinear C _ (tensorReversal C) T (cop T) M N f

theorem left_ext {M N : LeftModule T} {f g : M ⟶ N} (e : leftMap f = leftMap g) : f = g :=
  @RightModule.ext C _ (tensorReversal C) T (cop T) M N f g e

def transposeR [RightRigidCategory T.Algebra] (M : RightModule T) : LeftModule T :=
  LeftModule.ofCoaction T (M.objᘁ) (toLeft (M.objᘁ) M.ρ)
    (((slide_left M.ρ).counit _).mp M.counit)
    (((slide_left M.ρ).coassoc _).mp (by rw [delta]; exact M.coassoc))

def transposeL [LeftRigidCategory T.Algebra] (M : LeftModule T) : RightModule T where
  obj := ᘁ(LeftModule.algebra T M)
  ρ := toRight _ (LeftModule.ρ T M)
  counit := ((slide_right (LeftModule.ρ T M)).counit _).mpr (LeftModule.counit T M)
  coassoc := ((slide_right (LeftModule.ρ T M)).coassoc _).mpr
    (by rw [← delta]; exact LeftModule.coassoc T M)

theorem pairR [RightRigidCategory T.Algebra] (M : RightModule T) :
    @Slide T.Algebra _ _ M.obj (M.objᘁ) _ inferInstance M.ρ (LeftModule.ρ T (transposeR M)) :=
  slide_left (Y := M.objᘁ) M.ρ

theorem pairL [LeftRigidCategory T.Algebra] (M : LeftModule T) :
    @Slide T.Algebra _ _ (ᘁ(LeftModule.algebra T M)) (LeftModule.algebra T M) _ inferInstance (transposeL M).ρ (LeftModule.ρ T M) :=
  slide_right (X := ᘁ(LeftModule.algebra T M)) (LeftModule.ρ T M)

variable (T)

def dualR [RightRigidCategory T.Algebra] : RightModule T ⥤ (LeftModule T)ᵒᵖ where
  obj M := op (transposeR M)
  map {M N} f := (leftHom (M := transposeR N) (N := transposeR M) (f.mapᘁ)
    (((pairR M).colinear (pairR N) (coevaluation_comp_rightAdjointMate f.map).symm).mp
      f.colinear)).op
  map_id M := Quiver.Hom.unop_inj (left_ext (rightAdjointMate_id (X := M.obj)))
  map_comp f g := Quiver.Hom.unop_inj (left_ext (comp_rightAdjointMate (f := f.map) (g := g.map)))

def dualL [LeftRigidCategory T.Algebra] : LeftModule T ⥤ (RightModule T)ᵒᵖ where
  obj M := op (transposeL M)
  map {M N} f := Quiver.Hom.op (show transposeL N ⟶ transposeL M from
    ⟨ᘁ(leftMap f),((pairL N).colinear (pairL M) (coevaluation_comp_leftAdjointMate (leftMap f))).mpr
      (left_colinear f)⟩)
  map_id M := Quiver.Hom.unop_inj (RightModule.ext _ _ (leftAdjointMate_id (X := LeftModule.algebra T M)))
  map_comp f g := Quiver.Hom.unop_inj (RightModule.ext _ _ (comp_leftAdjointMate (f := leftMap f) (g := leftMap g)))

end CatLib.Bimonad.Integral
