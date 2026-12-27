/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:51:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorCrossing

/-! # The action and tensor laws of the sector crossing

The crossing on a Picard module is the evaluation of a monoidal natural
isomorphism in the center of the module dual. Its components are module
maps and multiplying two charges commutes with the crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits FusionCenter
open Functor.LaxLeftLinear Functor.LaxMonoidal CentralTranslationComparison
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteSemisimpleBimoduleCategory.linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (max z u)} [Category.{u} C]
    [BraidedFusionCategory k C] (M : PicardModule k C) {A : C ⥤ C} [A.Monoidal]
    (s : A ⋙ reverseBraided (A := C) ⋙ M.centralTransport ≅ reverseBraided (A := C))
    [s.hom.IsMonoidal]

local notation "R" => reverseBraided (A := C)
local notation "B" => M.fusionBimodule
local notation "T" => M.centralTransport
local notation "O" => CenterOpposite.functor C
local notation "K" => mapEquivalence M.fusionBimodule.rightActionDual
local notation "J" => DualModuleCategory.centerAction C M.fusionBimodule.carrier k

/-- The negative section, lifted to the center of the module dual. -/
def boundaryCenterIso : (A ⋙ R) ⋙ J ≅ (R ⋙ O) ⋙ K :=
  Functor.isoWhiskerLeft (A ⋙ R) (toCenter B M.translation) ≪≫
    (Functor.associator (A ⋙ R) (T ⋙ O) K).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator (A ⋙ R) T O).symm ≪≫
        Functor.isoWhiskerRight (Functor.associator A R T ≪≫ s) O) K

instance boundaryCenterIso_monoidal : (boundaryCenterIso.{u,z} M s).hom.IsMonoidal := by
  simp only [boundaryCenterIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

omit [A.Monoidal] [s.hom.IsMonoidal] in
theorem boundaryCenterIso_eval (X : C) (m : (B).carrier) :
    eval B ((boundaryCenterIso.{u,z} M s).hom.app X).f m =
      (M.boundaryCrossing s X m).hom := by
  simp only [boundaryCenterIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp]
  rfl

omit [A.Monoidal] [s.hom.IsMonoidal] in
/-- The crossing intertwines left translations via the half-braiding of
the negative section. -/
theorem boundaryCrossing_action (X Y : C) (m : (B).carrier) :
    (M.boundaryCrossing s X (Y ⊙ₗ m)).hom =
      (centralActionIso ((R).obj (A.obj X)) Y m).hom ≫
        Y ⊴ₗ (M.boundaryCrossing s X m).hom ≫
        μₗ (MonoidalRightAction.actionRight (B).carrier X) Y m := by
  rw [← boundaryCenterIso_eval.{u,z}, ← boundaryCenterIso_eval.{u,z}]
  have h := ((boundaryCenterIso.{u,z} M s).hom.app X).f.unmop.hom.comm Y m
  exact (Iso.inv_comp_eq (centralActionIso ((R).obj (A.obj X)) Y m)).mp h

local notation "V" => reverseBraided (A := C) ⋙ CenterOpposite.functor C

/-- Tensor compatibility of the actual charge crossings. The right-hand
associator is the action of the monoidal opposite on the same module. -/
theorem boundaryCrossing_tensor (X Y : C) (m : (B).carrier) :
    (αₗ (A.obj X) (A.obj Y) m).inv ≫ μ A X Y ⊵ₗ m ≫
      (M.boundaryCrossing s (X ⊗ Y) m).hom =
    A.obj X ⊴ₗ (M.boundaryCrossing s Y m).hom ≫
      (M.boundaryCrossing s X (m ⊙ᵣ Y)).hom ≫
      (αₗ ((V).obj X).1 ((V).obj Y).1 m).inv ≫ (μ V X Y).f ⊵ₗ m := by
  let t := (boundaryCenterIso.{u,z} M s).hom
  have h := NatTrans.IsMonoidal.tensor (τ := t) X Y
  rw [tensorHom_def'] at h
  have w := congrArg (evalCenter B m) h
  rw [← boundaryCenterIso_eval.{u,z}, ← boundaryCenterIso_eval.{u,z},
    ← boundaryCenterIso_eval.{u,z}]
  have l : evalCenter B m (μ ((A ⋙ R) ⋙ J) X Y ≫ t.app (X ⊗ Y)) =
      (αₗ (A.obj X) (A.obj Y) m).inv ≫ μ A X Y ⊵ₗ m ≫ eval B (t.app (X ⊗ Y)).f m := by
    change (_ ≫ (𝟙 _ ≫ μ A X Y) ⊵ₗ m) ≫ _ = _
    rw [Category.id_comp, Category.assoc]
    rfl
  rw [l] at w
  refine w.trans ?_
  change (_ ≫ _) ≫ (𝟙 _ ≫ _) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  rfl

end CatLib.PicardModule
