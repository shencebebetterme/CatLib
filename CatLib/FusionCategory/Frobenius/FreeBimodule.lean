/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:14:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HochschildTrace
public import CatLib.TensorCategory.Module.BimodulePresentation
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Free bimodules for the trace functor

In any monoidal category the two outer actions on (B ⊗ V) ⊗ B give
the left adjoint to forgetting both actions. When both translations by
B preserve pushouts, the forgetful functor preserves epimorphisms, so
projective generators in the base yield free projective bimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Adjunction
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {U V : C} {P Q : Bimod (Mon.mk B) (Mon.mk B)}

local notation "Fgt" => Bimod.forget (Mon.mk B) (B := Mon.mk B)

/-- The inclusion of generators into the free left module. -/
def insertLeft (V : C) : V ⟶ B ⊗ V := (λ_ V).inv ≫ η[B] ▷ V

/-- The inclusion of generators into the free bimodule. -/
def freeBimodUnit (V : C) : V ⟶ (freeBimod B V).X := insertLeft B V ≫ insert B (B ⊗ V)

theorem insert_natural (f : U ⟶ V) :
    insert B U ≫ f ▷ B = f ≫ insert B V := by
  rw [insert, insert, Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]

theorem insertLeft_natural (f : U ⟶ V) :
    insertLeft B U ≫ B ◁ f = f ≫ insertLeft B V := by
  rw [insertLeft, insertLeft, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

theorem freeLeft_insert (V : C) : B ◁ insertLeft B V ≫ freeLeft B V = 𝟙 _ := by
  rw [insertLeft, freeLeft, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  simp

/-- The unique extension of a map on generators to a free left module. -/
def leftLift (P : Bimod (Mon.mk B) (Mon.mk B)) (f : V ⟶ P.X) : B ⊗ V ⟶ P.X :=
  B ◁ f ≫ P.actLeft

theorem leftLift_linear (f : V ⟶ P.X) :
    freeLeft B V ≫ leftLift B P f = B ◁ leftLift B P f ≫ P.actLeft := by
  have ha : μ[B] ▷ P.X ≫ P.actLeft =
      (α_ B B P.X).hom ≫ B ◁ P.actLeft ≫ P.actLeft := P.left_assoc
  rw [freeLeft, leftLift, Category.assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, ha, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, Category.assoc]

/-- Extend a morphism on generators by both regular actions. -/
def freeBimodLift (P : Bimod (Mon.mk B) (Mon.mk B)) (f : V ⟶ P.X) :
    freeBimod B V ⟶ P where
  hom := leftLift B P f ▷ B ≫ P.actRight
  left_act_hom := by
    change extend B (freeLeft B V) ≫ leftLift B P f ▷ B ≫ P.actRight =
      B ◁ (leftLift B P f ▷ B ≫ P.actRight) ≫ P.actLeft
    have ha : P.actLeft ▷ B ≫ P.actRight =
        (α_ B P.X B).hom ≫ B ◁ P.actRight ≫ P.actLeft := P.middle_assoc
    rw [← Category.assoc, extend_map B (leftLift_linear B f), Category.assoc,
      extend, Category.assoc, ha, Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc]
  right_act_hom := by
    change right B (B ⊗ V) ≫ leftLift B P f ▷ B ≫ P.actRight =
      (leftLift B P f ▷ B ≫ P.actRight) ▷ B ≫ P.actRight
    have ha : P.X ◁ μ[B] ≫ P.actRight =
        (α_ P.X B B).inv ≫ P.actRight ▷ B ≫ P.actRight := P.right_assoc
    rw [← Category.assoc, right_map, Category.assoc, right, Category.assoc, ha,
      Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

theorem freeBimodUnit_lift (f : V ⟶ P.X) :
    freeBimodUnit B V ≫ (freeBimodLift B P f).hom = f := by
  have hu : P.X ◁ η[B] ≫ P.actRight = (ρ_ P.X).hom := P.actRight_one
  have hv : η[B] ▷ P.X ≫ P.actLeft = (λ_ P.X).hom := P.one_actLeft
  change (insertLeft B V ≫ insert B (B ⊗ V)) ≫ leftLift B P f ▷ B ≫ P.actRight = _
  rw [Category.assoc, ← Category.assoc (insert B _), insert_natural, Category.assoc,
    insert, Category.assoc, hu, Iso.inv_hom_id, Category.comp_id, leftLift,
    ← Category.assoc, insertLeft_natural, Category.assoc, insertLeft, Category.assoc,
    hv, Iso.inv_hom_id, Category.comp_id]

/-- The unit inclusion is left linear before adjoining the right factor. -/
theorem insert_linear (f : freeBimod B V ⟶ P) :
    freeLeft B V ≫ insert B _ ≫ f.hom = B ◁ (insert B _ ≫ f.hom) ≫ P.actLeft := by
  have ha : extend B (freeLeft B V) ≫ f.hom = B ◁ f.hom ≫ P.actLeft := f.left_act_hom
  rw [← Category.assoc, insert_left, Category.assoc, ha, whiskerLeft_comp, Category.assoc]

theorem freeBimodLift_unit (f : freeBimod B V ⟶ P) :
    freeBimodLift B P (freeBimodUnit B V ≫ f.hom) = f := by
  have h : leftLift B P (freeBimodUnit B V ≫ f.hom) = insert B _ ≫ f.hom := by
    rw [leftLift, freeBimodUnit, Category.assoc, whiskerLeft_comp, Category.assoc,
      ← insert_linear B f]
    rw [← Category.assoc, freeLeft_insert, Category.id_comp]
  apply Bimod.hom_ext
  have ha : right B (B ⊗ V) ≫ f.hom = f.hom ▷ B ≫ P.actRight := f.right_act_hom
  change leftLift B P (freeBimodUnit B V ≫ f.hom) ▷ B ≫ P.actRight = f.hom
  rw [h, comp_whiskerRight, Category.assoc, ← ha, ← Category.assoc, insert_right,
    Category.id_comp]

/-- The hom-set description of free bimodules, by evaluation on the
two units and extension by the outer actions. -/
def freeBimodHomEquiv (V : C) (P : Bimod (Mon.mk B) (Mon.mk B)) :
    (freeBimod B V ⟶ P) ≃ (V ⟶ P.X) where
  toFun f := freeBimodUnit B V ≫ f.hom
  invFun := freeBimodLift B P
  left_inv := freeBimodLift_unit B
  right_inv := freeBimodUnit_lift B

theorem freeBimodHomEquiv_natural (V : C) (P Q : Bimod (Mon.mk B) (Mon.mk B))
    (g : P ⟶ Q) (f : freeBimod B V ⟶ P) :
    freeBimodHomEquiv B V Q (f ≫ g) = freeBimodHomEquiv B V P f ≫ g.hom :=
  (Category.assoc _ _ _).symm

def freeBimodFunctor : C ⥤ Bimod (Mon.mk B) (Mon.mk B) :=
  Adjunction.leftAdjointOfEquiv (G := Fgt) (F_obj := freeBimod B)
    (freeBimodHomEquiv B) (freeBimodHomEquiv_natural B)

/-- No rigidity, exactness, or linearity is required for the adjunction. -/
def freeBimodAdjunction : freeBimodFunctor B ⊣ Fgt :=
  Adjunction.adjunctionOfEquivLeft (G := Fgt) (F_obj := freeBimod B)
    (freeBimodHomEquiv B) (freeBimodHomEquiv_natural B)

theorem freeBimodFunctor_map (f : U ⟶ V) :
    ((freeBimodFunctor B).map f).hom = (B ◁ f) ▷ B := by
  change (B ◁ (f ≫ (insertLeft B V ≫ insert B (B ⊗ V)) ≫ 𝟙 _) ≫
    extend B (freeLeft B V)) ▷ B ≫ right B (B ⊗ V) = _
  rw [Category.comp_id, whiskerLeft_comp, Category.assoc, whiskerLeft_comp,
    Category.assoc, ← insert_left, ← Category.assoc (B ◁ insertLeft B V), freeLeft_insert,
    Category.id_comp, comp_whiskerRight, Category.assoc, insert_right, Category.comp_id]

theorem freeBimodAdjunction_unit (V : C) :
    (freeBimodAdjunction B).unit.app V = freeBimodUnit B V := Category.comp_id _

theorem freeBimodAdjunction_counit (P : Bimod (Mon.mk B) (Mon.mk B)) :
    ((freeBimodAdjunction B).counit.app P).hom = P.actLeft ▷ B ≫ P.actRight := by
  change (B ◁ 𝟙 P.X ≫ P.actLeft) ▷ B ≫ P.actRight = _
  rw [whiskerLeft_id, Category.id_comp]

theorem freeBimod_projective_of_preserves [(Fgt).PreservesEpimorphisms]
    (V : C) [Projective V] : Projective (freeBimod B V) :=
  (freeBimodAdjunction B).map_projective V inferInstance

end Adjunction

section Colimits
variable {C : Type*} [Category* C] [MonoidalCategory C] (A B : Mon C)

variable (J : Type*) [Category* J] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (tensorLeft A.X)] [PreservesColimitsOfShape J (tensorRight B.X)]

/-- The two successive module monads create the colimits preserved by
both tensor translations. No rigidity or additive structure is needed. -/
@[instance_reducible] def bimod_forget_creates :
    CreatesColimitsOfShape J (Bimod.forget A (B := B)) := by
  let U := (rightModuleMonad B.X).forget
  let T := leftActionMonad (RightModules B.X) A.X
  let : PreservesColimitsOfShape J (rightModuleMonad B.X : C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape J (tensorRight B.X))
  let : HasColimitsOfShape J (RightModules B.X) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape U
  let e : U ⋙ tensorLeft A.X ≅ T.toFunctor ⋙ U :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro X Y f
      change A.X ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 A.X ⊗ₘ f.f)
      simp)
  let : PreservesColimitsOfShape J (T.toFunctor ⋙ U) := preservesColimitsOfShape_of_natIso e
  let : PreservesColimitsOfShape J T.toFunctor :=
    preservesColimitsOfShape_of_reflects_of_preserves T.toFunctor U
  exact (inferInstance : CreatesColimitsOfShape J
    ((Bimodule.actionModuleEquivalence A B).functor ⋙ T.forget ⋙ U))

theorem bimod_forget_preserves : PreservesColimitsOfShape J (Bimod.forget A (B := B)) := by
  let := bimod_forget_creates A B J
  infer_instance

theorem bimod_hasColimitsOfShape : HasColimitsOfShape J (Bimod A B) := by
  let := bimod_forget_creates A B J
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Bimod.forget A)

end Colimits

section Projectives
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {V : C} (P : Bimod (Mon.mk B) (Mon.mk B))

/-- A generating epimorphism on the underlying object extends to an
epimorphism from a free bimodule. -/
theorem freeBimodLift_epi (f : V ⟶ P.X) [Epi f] : Epi (freeBimodLift B P f) where
  left_cancellation g h e := by
    apply Bimod.hom_ext
    apply (cancel_epi f).mp
    have eq := congrArg (freeBimodHomEquiv B V _) e
    rw [freeBimodHomEquiv_natural, freeBimodHomEquiv_natural] at eq
    change (freeBimodUnit B V ≫ (freeBimodLift B P f).hom) ≫ g.hom =
      (freeBimodUnit B V ≫ (freeBimodLift B P f).hom) ≫ h.hom at eq
    rwa [freeBimodUnit_lift] at eq

variable [HasPushouts C] [PreservesColimitsOfShape WalkingSpan (tensorLeft B)]
    [PreservesColimitsOfShape WalkingSpan (tensorRight B)]

/-- Right exactness of both tensor translations suffices, since
preservation of pushouts gives preservation of epimorphisms. -/
theorem freeBimod_projective (V : C) [Projective V] : Projective (freeBimod B V) := by
  let := bimod_forget_preserves (Mon.mk B) (Mon.mk B) WalkingSpan
  exact freeBimod_projective_of_preserves B V

/-- A presentation by a free projective bimodule from a chosen
projective object surjecting onto the underlying object. -/
def freeBimodPresentation (f : V ⟶ P.X) [Projective V] [Epi f] :
    ProjectivePresentation P where
  p := freeBimod B V
  projective := freeBimod_projective B V
  f := freeBimodLift B P f
  epi := freeBimodLift_epi B P f

/-- Enough projectives pass to bimodules under the pushout hypotheses. -/
theorem bimod_enoughProjectives [EnoughProjectives C] :
    EnoughProjectives (Bimod (Mon.mk B) (Mon.mk B)) where
  presentation P := ⟨freeBimodPresentation B P (Projective.π P.X)⟩

end Projectives

end CatLib.Frobenius.Hochschild
