/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:00:50 +08:00
-/
module

public import CatLib.FusionCategory.AugmentedExtension
public import CatLib.FusionCategory.AugmentedProjection

/-! # Compatibility of descent with algebra maps and postcomposition -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A : C} [MonObj A] [IsCommMonObj A]
    (tr : ∀ X : C, Centralizes X A) (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)

local notation "E" => augmentedEquivalence F tr ha dom χ dim

@[reassoc]
theorem augmentedProjection_relativeAlgebraMap {B : C} [MonObj B] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u] {Z : Mon D} (f : F.mapMon.obj (Mon.mk B) ⟶ Z)
    (h : F.map u ≫ f.hom = χ.hom ≫ MonObj.one (X := Z.X)) :
    (augmentedProjection F tr ha dom χ dim).app (fromExtension u).X ≫
      (relativeAlgebraMap F tr ha dom χ dim u f h).hom = f.hom := by
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  have e : (RightModules.descentProjection F u χ tr (dom.transparent_image F tr) ha.1.2).hom ≫
      (relativeAlgebraMap F tr ha dom χ dim u f h).hom = f.hom :=
    congrArg Mon.Hom.hom
    (RightModules.descentProjection_map F u χ tr (dom.transparent_image F tr) ha.1.2 f h)
  rw [RightModules.descentProjection_hom] at e
  exact e

variable {P : Type*} [Category* P] (T : D ⥤ P)

/-- Postcompose descent, for example to change the identification of
the target category. -/
def postProjection :
    forget A ⋙ (F ⋙ T) ⟶ (E).equiv.functor ⋙ T :=
  (Functor.associator (forget A) F T).inv ≫
    Functor.whiskerRight (augmentedProjection F tr ha dom χ dim) T

instance postProjection_monoidal [MonoidalCategory P] [T.LaxMonoidal] :
    (postProjection F tr ha dom χ dim T).IsMonoidal := by
  unfold postProjection
  infer_instance

theorem postProjection_unit :
    (postProjection F tr ha dom χ dim T).app (𝟙_ (LocalModules A)) =
      T.map χ.hom ≫ T.map (ε (E).equiv.functor) := by
  simp only [postProjection,NatTrans.comp_app,Functor.whiskerRight_app,
    Functor.associator_inv_app,Category.id_comp,augmentedProjection_unit,Functor.map_comp]

end CatLib.LocalModules
