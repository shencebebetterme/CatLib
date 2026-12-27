/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:01:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LeftTranslationLaw
public import CatLib.TensorCategory.Module.BalancedInterchange

/-!
# The bimodule structure of the homogeneous inclusions

The base acts through the neutral marking. The left lineator of the
inclusion is the inverse translation map, and the balancing at the
neutral unit determines the right lineator.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory MonoidalOpposite TensorReassociation
open Functor.LaxMonoidal Functor.LaxLeftLinear BalancedBifunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (a : P.CoherentReassociation)
local notation "H" => a.pieces
local notation "J" => a.marking

abbrev inclusion (g : G) : (P.piece g).carrier ⥤ H := P.tag g

local instance baseLeft : MonoidalLeftAction B (H) := RestrictAction.action J H
local instance baseRight : MonoidalRightAction B (H) := RestrictAction.right J H
local instance baseBimodule : BimoduleCategory B B (H) := RestrictAction.bimoduleBoth J H

variable (g h : G)
local notation "F" i:max => inclusion a i

local instance tagLeft : (F g).LeftLinear B := by
  refine ModuleLineator.ofTensor (F g) (fun X m => (a.left X ((F g).obj m)).symm) ?_ ?_ ?_
  · intro X Y f m
    rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,Iso.comp_inv_eq]
    exact (a.left_natural f ((F g).obj m)).symm
  · intro X m n f
    rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,Iso.comp_inv_eq]
    exact ((a.unitMove X).leftIso_natural (a.unitMark X) ((F g).map f)).symm
  · intro X Y m
    let x := (F g).obj m
    change ((α_ ((J).obj X) ((J).obj Y) x).inv ≫ μ (J) X Y ▷ x) ≫
        (a.left (X ⊗ Y) x).inv =
      (J).obj X ◁ (a.left Y x).inv ≫ (a.left X ((a.L Y).obj x)).inv ≫ P.leftActComp X Y x
    apply (cancel_mono (a.left (X ⊗ Y) x).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,Category.assoc,
      ← a.left_assoc]
    have q := (a.unitMove X).leftIso_natural (a.unitMark X) (a.left Y x).hom
    change (a.L X).map (a.left Y x).hom ≫ _ = _ at q
    rw [reassoc_of% q,Iso.inv_hom_id_assoc,whiskerLeft_inv_hom_assoc]

abbrev restrictedTensor : BalancedBifunctor B (H) (H) (H) :=
  (regularTensor (H) (H)).changeBase J

def pairingIso : (P.product g h).tensor.obj.toFunctor ⋙ F (g*h) ≅
    (F g).prod (F h) ⋙ a.restrictedTensor.toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨m,n⟩ ⟨x,y⟩ ⟨f,r⟩
    rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    exact (P.presentation_map a.val f r).symm)


def lifted : LiftRight (P.product g h).tensor.obj a.restrictedTensor
    (F g) (F h) (F (g*h)) where
  i := a.pairingIso g h
  t m T := (a.right ((F g).obj m) T).symm
  natural {m n} f T := by
    rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,Iso.comp_inv_eq]
    exact ((a.unitMove T).rightIso_natural (a.unitMark T) ((F g).map f)).symm
  balance m T n := by
    let x := (F g).obj m
    let y := (F h).obj n
    change ((a.right x T).inv ⊗ₘ 𝟙 y) ≫ 𝟙 _ ≫ (a.unitMove T).b x y =
      (α_ x ((J).obj T) y).hom ≫ (𝟙 x ⊗ₘ (a.left T y).inv) ≫ 𝟙 _
    rw [tensorHom_id,id_tensorHom,Category.id_comp,Category.comp_id]
    apply (cancel_mono (x ◁ (a.left T y).hom)).mp
    rw [Category.assoc,(a.unitMove T).balance_tensor (a.unitMark T),
      inv_hom_whiskerRight_assoc,Category.assoc,whiskerLeft_inv_hom,Category.comp_id]

abbrev restrictedOuter : a.restrictedTensor.OuterActions B B :=
  RestrictAction.outer (J) (BimoduleTensorProduct.regularOuter (C := H))

theorem lifted_left (T : B) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (a.restrictedOuter.leftIso T ((F g).obj m) ((F h).obj n)).hom ≫
        (a.restrictedTensor.first ((F h).obj n)).map (μₗ (F g) T m) ≫
          (a.lifted g h).i.inv.app (T ⊙ₗ m,n) =
      T ⊴ₗ (a.lifted g h).i.inv.app (m,n) ≫
        μₗ (F (g*h)) T ((P.product g h).tensor.obj.toFunctor.obj (m,n)) ≫
          (F (g*h)).map ((P.product g h).outer.leftIso T m n).hom := by
  let x := (F g).obj m
  let y := (F h).obj n
  change (α_ ((J).obj T) x y).inv ≫ ((a.left T x).inv ⊗ₘ 𝟙 y) ≫ 𝟙 _ =
    (J).obj T ◁ 𝟙 _ ≫ (a.left T (x ⊗ y)).inv ≫ (a.unitMove T).l x y
  rw [tensorHom_id,Category.comp_id,whiskerLeft_id,Category.id_comp,Iso.eq_inv_comp,
    ← (a.unitMove T).leftIso_tensor (a.unitMark T),Category.assoc,Category.assoc,
    Iso.hom_inv_id_assoc,hom_inv_whiskerRight]
  exact Category.comp_id _

theorem faithful_unit_slice :
    ∃ n : (P.piece 1).carrier, (a.restrictedTensor.first ((F 1).obj n)).Faithful := by
  have h : (P.homogeneousGrading a.val).grade (𝟙_ H) = 1 :=
    (a.property.1.neutralTensor a.identityCorrection).neutral (𝟙_ B)
  obtain ⟨n,⟨i⟩⟩ := (P.presentation a.val).exhaustive 1 (𝟙_ H) h
  let t := (F 1).obj n
  let e : tensorRight t ≅ 𝟭 (H) :=
    (tensoringRight H).mapIso (show t ≅ 𝟙_ H from i) ≪≫ rightUnitorNatIso _
  let : (tensorRight t).Faithful := Functor.Faithful.of_iso e.symm
  refine ⟨n,⟨fun {x y} {f f'} p => (tensorRight t).map_injective ?_⟩⟩
  change f ▷ t = f' ▷ t
  rw [← tensorHom_id,← tensorHom_id]
  exact p

/-- Each homogeneous inclusion is a bimodule functor for the actions
of the marked base on the homogeneous category. -/
def tagBimodule : BimoduleFunctor B B (P.piece g).carrier (H) :=
  letI := a.faithful_unit_slice.choose_spec
  (a.lifted g 1).bimodule (P.product g 1).outer a.restrictedOuter
    (a.lifted_left g 1) a.faithful_unit_slice.choose

attribute [local instance] ModuleFunctor.toRightLinear

theorem tag_right_natural {X Y : B} (f : X ⟶ Y) (m : (P.piece g).carrier) :
    (F g).obj m ◁ (J).map f ≫ (a.right ((F g).obj m) Y).inv =
      (a.right ((F g).obj m) X).inv ≫ (F g).map (m ⊴ᵣ f) :=
  μₗ_naturality_left (a.tagBimodule g).toFunctor f.mop m

theorem tag_commute (X : B) (m : (P.piece g).carrier) (Y : B) :
    (α_ ((J).obj X) ((F g).obj m) ((J).obj Y)).inv ≫
      (a.left X ((F g).obj m)).inv ▷ (J).obj Y ≫ (a.right ((F g).obj (X ⊙ₗ m)) Y).inv =
    (J).obj X ◁ (a.right ((F g).obj m) Y).inv ≫ (a.left X ((F g).obj (m ⊙ᵣ Y))).inv ≫
      (F g).map (μₗ (MonoidalRightAction.actionRight (P.piece g).carrier Y) X m) :=
  (a.tagBimodule g).interchange X m Y

theorem tag_right_assoc (X Y : B) (m : (P.piece g).carrier) :
    ((α_ ((F g).obj m) ((J).obj X) ((J).obj Y)).hom ≫ (F g).obj m ◁ μ (J) X Y) ≫
        (a.right ((F g).obj m) (X ⊗ Y)).inv =
      (a.right ((F g).obj m) X).inv ▷ (J).obj Y ≫
        (a.right ((F g).obj (m ⊙ᵣ X)) Y).inv ≫ (F g).map (αₗ (mop Y) (mop X) m).inv :=
  (μₗ_associativity_inv (a.tagBimodule g).toFunctor (mop Y) (mop X) m).symm

@[reassoc] theorem tag_left_assoc (X Y : B) (m : (P.piece g).carrier) :
    (J).obj X ◁ (a.left Y ((F g).obj m)).inv ≫
      (a.left X ((F g).obj (Y ⊙ₗ m))).inv ≫ (F g).map (αₗ X Y m).inv =
    (α_ ((J).obj X) ((J).obj Y) ((F g).obj m)).inv ≫
      μ (J) X Y ▷ (F g).obj m ≫ (a.left (X ⊗ Y) ((F g).obj m)).inv := by
  rw [← Category.assoc (α_ _ _ _).inv]
  exact μₗ_associativity_inv (a.tagBimodule g).toFunctor X Y m

@[reassoc] theorem tag_act {X Y : B} (f : X ⟶ Y) (m : (P.piece g).carrier) :
    (J).map f ▷ (F g).obj m ≫ (a.left Y ((F g).obj m)).inv =
      (a.left X ((F g).obj m)).inv ≫ (F g).map (f ⊵ₗ m) :=
  μₗ_naturality_left (a.tagBimodule g).toFunctor f m

@[reassoc] theorem tag_left_map (T : B) {m n : (P.piece g).carrier} (f : m ⟶ n) :
    (a.left T ((F g).obj m)).inv ≫ (F g).map (T ⊴ₗ f) =
      (J).obj T ◁ (F g).map f ≫ (a.left T ((F g).obj n)).inv :=
  (μₗ_naturality_right (a.tagBimodule g).toFunctor T f).symm

@[reassoc] theorem tag_right_map (T : B) {m n : (P.piece g).carrier} (f : m ⟶ n) :
    (a.right ((F g).obj m) T).inv ≫ (F g).map (f ⊵ᵣ T) =
      (F g).map f ▷ (J).obj T ≫ (a.right ((F g).obj n) T).inv :=
  (μₗ_naturality_right (a.tagBimodule g).toFunctor (mop T) f).symm

end CatLib.PicardMultiplication.CoherentReassociation
