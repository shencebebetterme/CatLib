/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:56:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralPlacement

/-! # Crossing a transformed central charge

A comparison of central translations gives an actual crossing. Its
multiplication laws can be tested before evaluating the translations.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Functor.OplaxLeftLinear
open Functor.LaxLeftLinear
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
local notation "L" X:max => Functor.obj T X

/-- Cross a charge by changing the central translation between the
two evaluations. -/
def passage {X Y : C} {m : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L Y).unmop.toFunctor.obj m) :
    m ⊗ (F X) ≅ (F Y) ⊗ m :=
  (placeRight e X m).symm ≪≫ q ≪≫ placeLeft e Y m

@[reassoc] theorem passage_spec {X Y : C} {m : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L Y).unmop.toFunctor.obj m) :
    (placeRight e X m).hom ≫ (passage e q).hom = q.hom ≫ (placeLeft e Y m).hom := by
  rw [passage,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc,Iso.trans_hom]

@[reassoc] theorem passage_inv_spec {X Y : C} {m : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L Y).unmop.toFunctor.obj m) :
    (placeLeft e Y m).hom ≫ (passage e q).inv = q.inv ≫ (placeRight e X m).hom := by
  rw [passage,Iso.trans_inv,Iso.symm_inv,Iso.trans_inv,Category.assoc,Iso.hom_inv_id_assoc]

@[reassoc] theorem passage_natural {X Y : C} {m n : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L Y).unmop.toFunctor.obj m)
    (p : (L X).unmop.toFunctor.obj n ≅ (L Y).unmop.toFunctor.obj n)
    (f : m ⟶ n) (h : (L X).unmop.toFunctor.map f ≫ p.hom =
      q.hom ≫ (L Y).unmop.toFunctor.map f) :
    f ▷ (F X) ≫ (passage e p).hom = (passage e q).hom ≫ (F Y) ◁ f := by
  apply (cancel_epi (placeRight e X m).hom).mp
  rw [← placeRight_naturality_assoc,passage_spec,passage_spec_assoc,reassoc_of% h,placeLeft_naturality]

@[reassoc] theorem passage_charge {X Y U V : C} {m : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L Y).unmop.toFunctor.obj m)
    (p : (L U).unmop.toFunctor.obj m ≅ (L V).unmop.toFunctor.obj m)
    (f : X ⟶ U) (g : Y ⟶ V)
    (h : (T.map f).unmop.hom.app m ≫ p.hom = q.hom ≫ (T.map g).unmop.hom.app m) :
    m ◁ (Z.map f).f ≫ (passage e p).hom = (passage e q).hom ≫ (Z.map g).f ▷ m := by
  apply (cancel_epi (placeRight e X m).hom).mp
  rw [← placeRight_charge_assoc,passage_spec,passage_spec_assoc,reassoc_of% h,placeLeft_charge]

theorem passage_product_inv {X Y U V : C} {m n : K}
    (q : (L Y).unmop.toFunctor.obj m ≅ (L U).unmop.toFunctor.obj m)
    (p : (L X).unmop.toFunctor.obj n ≅ (L Y).unmop.toFunctor.obj n)
    (r : (L X).unmop.toFunctor.obj (m ⊗ n) ≅ (L V).unmop.toFunctor.obj (m ⊗ n))
    (f : U ⟶ V)
    (h : (T.map f).unmop.hom.app (m ⊗ n) ≫ r.inv ≫ δₗ (L X).unmop.toFunctor m n =
      δₗ (L U).unmop.toFunctor (mop n) m ≫ q.inv ▷ n ≫ μₗ (L Y).unmop.toFunctor (mop n) m ≫
        δₗ (L Y).unmop.toFunctor m n ≫ m ◁ p.inv) :
    (Z.map f).f ▷ (m ⊗ n) ≫ (passage e r).inv ≫ (α_ m n (F X)).hom =
      (α_ (F U) m n).inv ≫ (passage e q).inv ▷ n ≫ (α_ m (F Y) n).hom ≫ m ◁ (passage e p).inv := by
  apply (cancel_epi (placeLeft e U (m ⊗ n)).hom).mp
  rw [← placeLeft_charge_assoc,passage_inv_spec_assoc,← placeRight_pair,reassoc_of% h,
    ← whiskerLeft_comp,← passage_inv_spec,whiskerLeft_comp,← placeRight_middle_assoc,
    Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  rw [← placeLeft_pair]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,
    passage_inv_spec]

theorem passage_product {X Y U V : C} {m n : K}
    (q : (L Y).unmop.toFunctor.obj m ≅ (L U).unmop.toFunctor.obj m)
    (p : (L X).unmop.toFunctor.obj n ≅ (L Y).unmop.toFunctor.obj n)
    (r : (L X).unmop.toFunctor.obj (m ⊗ n) ≅ (L V).unmop.toFunctor.obj (m ⊗ n))
    (f : U ⟶ V)
    (h : (T.map f).unmop.hom.app (m ⊗ n) ≫ r.inv ≫ δₗ (L X).unmop.toFunctor m n =
      δₗ (L U).unmop.toFunctor (mop n) m ≫ q.inv ▷ n ≫ μₗ (L Y).unmop.toFunctor (mop n) m ≫
        δₗ (L Y).unmop.toFunctor m n ≫ m ◁ p.inv) :
    (α_ m n (F X)).inv ≫ (passage e r).hom =
      m ◁ (passage e p).hom ≫ (α_ m (F Y) n).inv ≫ (passage e q).hom ▷ n ≫
        (α_ (F U) m n).hom ≫ (Z.map f).f ▷ (m ⊗ n) := by
  let c := whiskerLeftIso m (passage e p) ≪≫ (α_ m (F Y) n).symm ≪≫
    whiskerRightIso (passage e q) n ≪≫ α_ (F U) m n
  have v : (Z.map f).f ▷ (m ⊗ n) ≫ (passage e r).inv ≫ (α_ m n (F X)).hom = c.inv := by
    simp only [c,Iso.trans_inv,Iso.symm_inv,whiskerRightIso_inv,whiskerLeftIso_inv,Category.assoc]
    exact passage_product_inv e q p r f h
  have w : (α_ m n (F X)).inv ≫ (passage e r).hom = c.hom ≫ (Z.map f).f ▷ (m ⊗ n) := by
    apply (cancel_epi c.inv).mp
    rw [Iso.inv_hom_id_assoc,← v]
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [w,c,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,Category.assoc]

variable [MonoidalCategory C] [T.Monoidal] [BraidedCategory C] [Z.Braided] [e.hom.IsMonoidal]

theorem passage_tensor {X Y U V W : C} {m : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L U).unmop.toFunctor.obj m)
    (p : (L Y).unmop.toFunctor.obj m ≅ (L V).unmop.toFunctor.obj m)
    (r : (L (X ⊗ Y)).unmop.toFunctor.obj m ≅ (L W).unmop.toFunctor.obj m)
    (f : U ⊗ V ⟶ W)
    (h : (μ T Y X).unmop.hom.app m ≫ (T.map (β_ Y X).hom).unmop.hom.app m ≫ r.hom =
      (L Y).unmop.toFunctor.map q.hom ≫
        (μ T Y U ≫ T.map (β_ Y U).hom ≫ δ T U Y).unmop.hom.app m ≫
        (L U).unmop.toFunctor.map p.hom ≫ (μ T U V).unmop.hom.app m ≫ (T.map f).unmop.hom.app m) :
    (α_ m (F X) (F Y)).hom ≫ m ◁ (μ Z X Y).f ≫ (passage e r).hom =
      (passage e q).hom ▷ (F Y) ≫ (α_ (F U) m (F Y)).hom ≫ (F U) ◁ (passage e p).hom ≫
        (α_ (F U) (F V) m).inv ≫ (μ Z U V).f ▷ m ≫ (Z.map f).f ▷ m := by
  apply (cancel_epi (placeRight e Y (m ⊗ (F X))).hom).mp
  apply (cancel_epi ((L Y).unmop.toFunctor.map (placeRight e X m).hom)).mp
  rw [← placeRight_reversed_assoc,passage_spec,reassoc_of% h,placeLeft_charge,placeLeft_tensor_assoc,
    ← Functor.map_comp_assoc,← passage_spec,Functor.map_comp,Category.assoc,
    placeLeft_naturality_assoc,place_interchange_assoc,
    ← placeRight_naturality_assoc,← (L Y).unmop.toFunctor.map_comp_assoc (placeRight e X m).hom,passage_spec,Functor.map_comp,Category.assoc]

@[reassoc] theorem placeLeft_interchange (Y U : C) (m : K) :
    (μ T Y U ≫ T.map (β_ Y U).hom ≫ δ T U Y).unmop.hom.app m ≫
      (L U).unmop.toFunctor.map (placeLeft e Y m).hom ≫
        (placeLeft e U ((F Y) ⊗ m)).hom ≫ (α_ (F U) (F Y) m).inv =
    (L Y).unmop.toFunctor.map (placeLeft e U m).hom ≫ (placeLeft e Y ((F U) ⊗ m)).hom ≫
      (α_ (F Y) (F U) m).inv ≫ ((Z.obj Y).2.β (F U)).hom ▷ m := by
  have w : (μ Z Y U).f ≫ (Z.map (β_ Y U).hom).f =
      ((Z.obj Y).2.β (F U)).hom ≫ (μ Z U Y).f := by rw [← Center.comp_f,Functor.Braided.braided]; rfl
  have i : IsIso (μ Z U Y).f := inferInstanceAs (IsIso ((Center.forget K).map (μ Z U Y)))
  apply (cancel_mono ((μ Z U Y).f ▷ m)).mp
  simp only [Category.assoc]
  rw [← placeLeft_tensor,← comp_whiskerRight,← w,comp_whiskerRight,← placeLeft_tensor_assoc,
    ← placeLeft_charge]
  have z : (μ T Y U ≫ T.map (β_ Y U).hom ≫ δ T U Y).unmop.hom.app m ≫
      (μ T U Y).unmop.hom.app m =
      (μ T Y U).unmop.hom.app m ≫ (T.map (β_ Y U).hom).unmop.hom.app m :=
    congrArg (fun f => f.unmop.hom.app m)
      (show (μ T Y U ≫ T.map (β_ Y U).hom ≫ δ T U Y) ≫ μ T U Y = μ T Y U ≫ T.map (β_ Y U).hom by
        rw [Category.assoc,Category.assoc,δ_μ,Category.comp_id])
  rw [reassoc_of% z]

theorem passage_action {X Y U : C} {m : K}
    (q : (L X).unmop.toFunctor.obj m ≅ (L U).unmop.toFunctor.obj m)
    (r : (L X).unmop.toFunctor.obj ((L Y).unmop.toFunctor.obj m) ≅
      (L U).unmop.toFunctor.obj ((L Y).unmop.toFunctor.obj m))
    (h : r.hom = (μ T X Y ≫ T.map (β_ X Y).hom ≫ δ T Y X).unmop.hom.app m ≫
      (L Y).unmop.toFunctor.map q.hom ≫
        (μ T Y U ≫ T.map (β_ Y U).hom ≫ δ T U Y).unmop.hom.app m) :
    (placeLeft e Y m).hom ▷ (F X) ≫ (α_ (F Y) m (F X)).hom ≫
      (F Y) ◁ (passage e q).hom ≫ (α_ (F Y) (F U) m).inv ≫ ((Z.obj Y).2.β (F U)).hom ▷ m =
      (passage e r).hom ≫ (F U) ◁ (placeLeft e Y m).hom ≫ (α_ (F U) (F Y) m).inv := by
  apply (cancel_epi (placeRight e X ((L Y).unmop.toFunctor.obj m)).hom).mp
  rw [← placeRight_naturality_assoc,← place_interchange_assoc,← placeLeft_naturality_assoc,
    ← Functor.map_comp_assoc,passage_spec,Functor.map_comp,Category.assoc,passage_spec_assoc,h,
    Category.assoc,Category.assoc,← placeLeft_naturality_assoc,placeLeft_interchange]

end CatLib.BimoduleFunctor
