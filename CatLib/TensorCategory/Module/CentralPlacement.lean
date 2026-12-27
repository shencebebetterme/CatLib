/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:52:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.CenterBraidingCriterion

/-! # Evaluating a central action on either side

An identification of a bimodule endofunctor with a central action gives two
evaluations. The two colineators recover their values on tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {C K : Type*} [Category* C] [Category* K] [MonoidalCategory K]
local notation "B" => BimoduleFunctor K K K K
local notation "R" => regularCenter K
variable {T : C ⥤ (BimoduleFunctor K K K K)ᴹᵒᵖ} {Z : C ⥤ Center K} (e : T ≅ Z ⋙ regularCenter K)
local notation "F" X:max => Sigma.fst (Z.obj X)

/-- Put the acting object on the right. -/
def placeRight (X : C) (m : K) : (T.obj X).unmop.toFunctor.obj m ≅ m ⊗ (F X) :=
  (forget.mapIso ((unmopFunctor B).mapIso (e.app X))).app m

/-- Put the acting object on the left. -/
def placeLeft (X : C) (m : K) : (T.obj X).unmop.toFunctor.obj m ≅ (F X) ⊗ m :=
  placeRight e X m ≪≫ ((Z.obj X).2.β m).symm

@[reassoc] theorem placeRight_naturality (X : C) {m n : K} (f : m ⟶ n) :
    (T.obj X).unmop.toFunctor.map f ≫ (placeRight e X n).hom = (placeRight e X m).hom ≫ f ▷ (F X) :=
  (e.hom.app X).unmop.hom.naturality f

@[reassoc] theorem placeLeft_naturality (X : C) {m n : K} (f : m ⟶ n) :
    (T.obj X).unmop.toFunctor.map f ≫ (placeLeft e X n).hom = (placeLeft e X m).hom ≫ (F X) ◁ f := by
  apply (cancel_mono ((Z.obj X).2.β n).hom).mp
  simp only [placeLeft,Iso.trans_hom,Iso.symm_hom,Category.assoc,HalfBraiding.naturality,
    Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc,placeRight_naturality]

@[reassoc] theorem placeRight_charge {X Y : C} (f : X ⟶ Y) (m : K) :
    (T.map f).unmop.hom.app m ≫ (placeRight e Y m).hom =
      (placeRight e X m).hom ≫ m ◁ (Z.map f).f :=
  congrArg (fun a : T.obj X ⟶ (Z ⋙ R).obj Y => a.unmop.hom.app m) (e.hom.naturality f)

@[reassoc] theorem placeLeft_charge {X Y : C} (f : X ⟶ Y) (m : K) :
    (T.map f).unmop.hom.app m ≫ (placeLeft e Y m).hom =
      (placeLeft e X m).hom ≫ (Z.map f).f ▷ m := by
  apply (cancel_mono ((Z.obj Y).2.β m).hom).mp
  simp only [placeLeft,Iso.trans_hom,Iso.symm_hom,Category.assoc,Center.Hom.comm,
    Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc,placeRight_charge]

@[reassoc] theorem placeRight_pair (X : C) (m n : K) :
    δₗ (T.obj X).unmop.toFunctor m n ≫ m ◁ (placeRight e X n).hom =
      (placeRight e X (m ⊗ n)).hom ≫ (α_ m n (F X)).hom := by
  rw [← regular_leftLineator (Z.obj X) m n]
  exact (e.hom.app X).unmop.asLeft.comm_colineator m n

@[reassoc] theorem placeRight_middle (X : C) (m n : K) :
    δₗ (T.obj X).unmop.toFunctor (mop n) m ≫ (placeRight e X m).hom ▷ n ≫ (α_ m (F X) n).hom =
      δₗ (T.obj X).unmop.toFunctor m n ≫ m ◁ (placeLeft e X n).hom := by
  have h : δₗ (T.obj X).unmop.toFunctor (mop n) m ≫ (placeRight e X m).hom ▷ n =
      (placeRight e X (m ⊗ n)).hom ≫ δₗ ((R).obj (Z.obj X)).unmop.toFunctor (mop n) m :=
    (e.hom.app X).unmop.asRight.comm_colineator (mop n) m
  rw [← Category.assoc,h,regularCenter_rightLineator,placeLeft,Iso.trans_hom,Iso.symm_hom,
    whiskerLeft_comp,placeRight_pair_assoc]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc] theorem placeLeft_pair (X : C) (m n : K) :
    δₗ (T.obj X).unmop.toFunctor (mop n) m ≫ (placeLeft e X m).hom ▷ n ≫ (α_ (F X) m n).hom =
      (placeLeft e X (m ⊗ n)).hom := by
  apply (cancel_mono ((Z.obj X).2.β (m ⊗ n)).hom).mp
  rw [placeLeft,placeLeft,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,Iso.symm_hom,Category.assoc (placeRight e X (m ⊗ n)).hom,
    Iso.inv_hom_id,Category.comp_id,HalfBraiding.monoidal,comp_whiskerRight]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,
    Category.comp_id]
  rw [placeRight_middle_assoc,placeLeft,Iso.trans_hom,Iso.symm_hom,whiskerLeft_comp,
    Category.assoc (m ◁ _),placeRight_pair_assoc,← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp,
    Iso.hom_inv_id,Category.comp_id]

@[reassoc] theorem placeLeft_beta (X : C) (m : K) :
    (placeLeft e X m).hom ≫ ((Z.obj X).2.β m).hom = (placeRight e X m).hom := by
  rw [placeLeft,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]

section
variable [MonoidalCategory C] [T.Monoidal] [Z.Monoidal] [e.hom.IsMonoidal]

@[reassoc] theorem placeRight_tensor (X Y : C) (m : K) :
    (μ T X Y).unmop.hom.app m ≫ (placeRight e (X ⊗ Y) m).hom =
      (T.obj X).unmop.toFunctor.map (placeRight e Y m).hom ≫
        (placeRight e X (m ⊗ (F Y))).hom ≫ (α_ m (F Y) (F X)).hom ≫
          m ◁ ((Z.obj X).2.β (F Y)).inv ≫ m ◁ (μ Z X Y).f := by
  have w := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have p := congrArg (fun f => f.unmop.hom.app m) w
  rw [comp_μ] at p
  change (μ T X Y).unmop.hom.app m ≫ (placeRight e (X ⊗ Y) m).hom =
      ((T.obj X).unmop.toFunctor.map (placeRight e Y m).hom ≫ (placeRight e X (m ⊗ (F Y))).hom) ≫
        (μ R (Z.obj X) (Z.obj Y)).unmop.hom.app m ≫ m ◁ (μ Z X Y).f at p
  rw [regularCenter_tensorator,Category.assoc,Category.assoc] at p
  exact p

omit [MonoidalCategory C] [T.Monoidal] [Z.Monoidal] [e.hom.IsMonoidal] in
@[reassoc] theorem placeLeft_cross (X : C) (m n : K) :
    (placeLeft e X (m ⊗ n)).hom ≫ (α_ (F X) m n).inv ≫
      ((Z.obj X).2.β m).hom ▷ n ≫ (α_ m (F X) n).hom =
    (placeRight e X (m ⊗ n)).hom ≫ (α_ m n (F X)).hom ≫ m ◁ ((Z.obj X).2.β n).inv := by
  rw [← placeLeft_pair,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc,placeLeft,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,placeRight_middle,placeLeft,Iso.trans_hom,Iso.symm_hom,
    whiskerLeft_comp,placeRight_pair_assoc]

@[reassoc] theorem placeLeft_tensor (X Y : C) (m : K) :
    (μ T X Y).unmop.hom.app m ≫ (placeLeft e (X ⊗ Y) m).hom =
      (T.obj X).unmop.toFunctor.map (placeLeft e Y m).hom ≫
        (placeLeft e X ((F Y) ⊗ m)).hom ≫ (α_ (F X) (F Y) m).inv ≫ (μ Z X Y).f ▷ m := by
  apply (cancel_mono ((Z.obj (X ⊗ Y)).2.β m).hom).mp
  have w : ((Z.obj X ⊗ Z.obj Y).2.β m).hom =
      (α_ (F X) (F Y) m).hom ≫ (F X) ◁ ((Z.obj Y).2.β m).hom ≫
        (α_ (F X) m (F Y)).inv ≫ ((Z.obj X).2.β m).hom ▷ (F Y) ≫ (α_ m (F X) (F Y)).hom := rfl
  simp only [Category.assoc,Center.Hom.comm,w,Iso.inv_hom_id_assoc]
  rw [placeLeft_beta,placeRight_tensor,← placeLeft_naturality_assoc,← Functor.map_comp_assoc,
    placeLeft_beta,placeLeft_cross_assoc]

end

variable [MonoidalCategory C] [T.Monoidal] [BraidedCategory C] [Z.Braided] [e.hom.IsMonoidal]

@[reassoc] theorem place_interchange (X Y : C) (m : K) :
    (μ T X Y ≫ T.map (β_ X Y).hom ≫ δ T Y X).unmop.hom.app m ≫
      (T.obj Y).unmop.toFunctor.map (placeRight e X m).hom ≫
        (placeLeft e Y (m ⊗ (F X))).hom =
      (T.obj X).unmop.toFunctor.map (placeLeft e Y m).hom ≫
        (placeRight e X ((F Y) ⊗ m)).hom ≫ (α_ (F Y) m (F X)).hom := by

  have q : μ (Z ⋙ R) X Y ≫ (Z ⋙ R).map (β_ X Y).hom ≫ δ (Z ⋙ R) Y X =
      μ R (Z.obj X) (Z.obj Y) ≫ (R).map (β_ (Z.obj X) (Z.obj Y)).hom ≫ δ R (Z.obj Y) (Z.obj X) := by
    rw [comp_μ,comp_δ,Functor.comp_map,Category.assoc,
      ← (R).map_comp_assoc,Functor.Braided.braided,Functor.map_comp,Category.assoc,
      ← (R).map_comp_assoc (μ Z Y X) (δ Z Y X),μ_δ,(R).map_id,Category.id_comp]
  have w := intertwine_crossing e X Y
  rw [q] at w
  have p := congrArg (fun f => f.unmop.hom.app m) w.symm
  change (μ T X Y ≫ T.map (β_ X Y).hom ≫ δ T Y X).unmop.hom.app m ≫
    (T.obj Y).unmop.toFunctor.map (placeRight e X m).hom ≫ (placeRight e Y (m ⊗ (F X))).hom =
      ((T.obj X).unmop.toFunctor.map (placeRight e Y m).hom ≫ (placeRight e X (m ⊗ (F Y))).hom) ≫
      (μ R _ _ ≫ (R).map (β_ (Z.obj X) (Z.obj Y)).hom ≫ δ R _ _).unmop.hom.app m at p
  apply (cancel_mono ((α_ (F Y) m (F X)).inv ≫ ((Z.obj Y).2.β m).hom ▷ (F X) ≫
    (α_ m (F Y) (F X)).hom)).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc,placeLeft_cross]
  rw [reassoc_of% p,regular_braiding_app]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,Iso.hom_inv_id,
    whiskerLeft_id,Category.comp_id]
  rw [← placeRight_naturality_assoc, ← Functor.map_comp_assoc,placeLeft_beta]

@[reassoc] theorem placeRight_reversed (X Y : C) (m : K) :
    (μ T Y X).unmop.hom.app m ≫ (T.map (β_ Y X).hom).unmop.hom.app m ≫
      (placeRight e (X ⊗ Y) m).hom =
      (T.obj Y).unmop.toFunctor.map (placeRight e X m).hom ≫
        (placeRight e Y (m ⊗ (F X))).hom ≫ (α_ m (F X) (F Y)).hom ≫ m ◁ (μ Z X Y).f := by
  have w : (μ Z Y X).f ≫ (Z.map (β_ Y X).hom).f =
      ((Z.obj Y).2.β (F X)).hom ≫ (μ Z X Y).f :=
    by rw [← Center.comp_f,Functor.Braided.braided]; rfl
  rw [placeRight_charge,placeRight_tensor_assoc,← whiskerLeft_comp,w,whiskerLeft_comp,
    ← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp]

end CatLib.BimoduleFunctor
