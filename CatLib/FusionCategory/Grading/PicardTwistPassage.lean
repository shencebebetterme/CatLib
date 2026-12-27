/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:58:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTwistProduct
public import CatLib.FusionCategory.Grading.PicardCentralBraiding
public import CatLib.TensorCategory.Module.CentralPassage
public import CatLib.CategoryTheory.Monoidal.HalfBraidingSquare

/-! # The prescribed crossings on corrected homogeneous objects -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction BraidedAut
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal BimoduleFunctor
open Functor.OplaxLeftLinear Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {a : P.Reassociation} {b : P.NeutralCharge}
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal] (t : b.Twist D)
local notation "A" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)

namespace NeutralCharge.Twist

omit [IsAlgClosed k] in
theorem product_carry (g h : G) (X : C) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    let V := P.product g h
    let y := V.tensor.obj.toFunctor.obj (m,n)
    let Y := (A h).obj X
    ((actionMul D (Discrete.mk g) (Discrete.mk h)).hom.app X) ⊵ₗ y ≫
      ((t.charge (g*h)).iso X y).inv ≫ V.outer.carry n (b.iso g X m).hom =
    (V.outer.leftIso ((A g).obj Y) m n).hom ≫
      (V.tensor.obj.first n).map ((t.charge g).iso Y m).inv ≫
      (V.outer.leftIso Y m n).inv ≫ V.outer.carry n (b.iso g Y m).hom ≫
      (V.tensor.obj.second m).map ((t.charge h).iso X n).inv := by
  dsimp only
  let V := P.product g h
  let T := V.tensor.obj
  let Y := (A h).obj X
  apply (cancel_mono ((T.second m).map (b.iso h X n).hom)).mp
  have w : V.outer.carry n (b.iso g X m).hom ≫ (T.second m).map (b.iso h X n).hom =
      (b.iso (g*h) X (T.toFunctor.obj (m,n))).hom ≫ (V.outer.rightIso m n X).hom := by
    rw [b.pair, BalancedBifunctor.OuterActions.carry,BalancedBifunctor.contract_eq]
    simp only [Category.assoc]
    rfl
  simp only [Category.assoc]
  erw [w,t.product g h X m n]
  unfold BalancedBifunctor.OuterActions.carry
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  erw [← (T.second m).map_comp, ← (T.first n).map_comp_assoc]
  rfl

end NeutralCharge.Twist

namespace CompatibleReassociation
variable (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)
local notation "K" => corrected h j
local notation "T" => actionFunctor h j b
local notation "Z" => centerFunctor h j b
local notation "F" => (Z) ⋙ Center.forget (K)
local notation "L" X:max => centralTranslation h j b X
local notation "E" => regularComparison (T)

/-- Change of charge inside one homogeneous piece. -/
def inside (m : K) (X : C) :
    (L X).toFunctor.obj m ≅ (L ((A m.degree).obj X)).toFunctor.obj m :=
  (P.tag _).mapIso ((t.charge m.degree).iso X m.obj)

/-- The actual passage of a neutral charge across a homogeneous object. -/
def crossing (m : K) (X : C) :
    m ⊗ (F).obj X ≅ (F).obj ((A m.degree).obj X) ⊗ m :=
  passage (X := X) (Y := (A m.degree).obj X) (m := m) E (inside t h j m X)

theorem crossing_charge (m : K) {X Y : C} (f : X ⟶ Y) :
    m ◁ (F).map f ≫ (crossing t h j m Y).hom =
      (crossing t h j m X).hom ≫ (F).map ((A m.degree).map f) ▷ m := by
  refine passage_charge E (X := X) (Y := (A m.degree).obj X) (U := Y) (V := (A m.degree).obj Y)
    (m := m) (inside t h j m X) (inside t h j m Y) f ((A m.degree).map f) ?_
  have w := congrArg (P.tag _).map ((t.charge m.degree).charge f m.obj)
  rw [Functor.map_comp,Functor.map_comp] at w
  exact w

theorem crossing_natural (g : G) {x y : (P.piece g).carrier} (f : x ⟶ y) (X : C) :
    (show (show K from (P.tag g).obj x) ⟶ (show K from (P.tag g).obj y) from (P.tag g).map f) ▷ (F).obj X ≫ (crossing t h j ((P.tag g).obj y) X).hom =
      (crossing t h j ((P.tag g).obj x) X).hom ≫ (F).obj ((A g).obj X) ◁ (P.tag g).map f := by
  refine passage_natural E (X := X) (Y := (A g).obj X)
    (m := (P.tag g).obj x) (n := (P.tag g).obj y)
    (inside t h j _ X) (inside t h j _ X) ((P.tag g).map f) ?_
  have w := congrArg (P.tag g).map ((t.charge g).naturality X f)
  rw [Functor.map_comp,Functor.map_comp] at w
  exact w

theorem crossing_tensor (hb : b.Positive) (m : K) (X Y : C) :
    (α_ m ((F).obj X) ((F).obj Y)).hom ≫ m ◁ μ F X Y ≫ (crossing t h j m (X ⊗ Y)).hom =
      (crossing t h j m X).hom ▷ (F).obj Y ≫
        (α_ ((F).obj ((A m.degree).obj X)) m ((F).obj Y)).hom ≫
        (F).obj ((A m.degree).obj X) ◁ (crossing t h j m Y).hom ≫
        (α_ ((F).obj ((A m.degree).obj X)) ((F).obj ((A m.degree).obj Y)) m).inv ≫
        μ ((A m.degree) ⋙ F) X Y ▷ m := by
  let : ((T) ⋙ (regularCenterEquivalence (K)).inverse).Braided := h.centerBraided j b hb
  have u : ∀ X Y, μ F X Y = (μ Z X Y).f := by
    intro X Y
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    rfl
  rw [comp_μ (A m.degree) F,u,u,comp_whiskerRight]
  refine passage_tensor E (X := X) (Y := Y) (U := (A m.degree).obj X) (V := (A m.degree).obj Y)
    (W := (A m.degree).obj (X ⊗ Y)) (m := m) (inside t h j m X) (inside t h j m Y)
    (inside t h j m (X ⊗ Y)) (μ (A m.degree) X Y) ?_
  erw [h.action_braiding_app j b Y ((A m.degree).obj X) m.degree m.obj]
  have v := congrArg (fun f => (αₗ Y X m.obj).inv ≫ (β_ Y X).hom ⊵ₗ m.obj ≫ f)
    ((t.charge m.degree).tensor X Y m.obj)
  simp only [← comp_actionHomLeft_assoc,Iso.hom_inv_id,id_actionHomLeft,Category.id_comp,
    Iso.inv_hom_id_assoc] at v
  have w := congrArg (P.tag m.degree).map v
  simp only [Functor.map_comp] at w
  exact w

local notation "J" Y:max m:max => placeLeft (X := Y) (m := m) E

theorem crossing_action (hb : b.Positive) (m : K) (X Y : C) :
    (J Y m).hom ▷ (F).obj X ≫ (α_ ((F).obj Y) m ((F).obj X)).hom ≫
      (F).obj Y ◁ (crossing t h j m X).hom ≫
      (α_ ((F).obj Y) ((F).obj ((A m.degree).obj X)) m).inv ≫
      (((Z).obj Y).2.β ((F).obj ((A m.degree).obj X))).hom ▷ m =
      (crossing t h j ((L Y).toFunctor.obj m) X).hom ≫
        (F).obj ((A m.degree).obj X) ◁ (J Y m).hom ≫
        (α_ ((F).obj ((A m.degree).obj X)) ((F).obj Y) m).inv := by
  let : ((T) ⋙ (regularCenterEquivalence (K)).inverse).Braided := h.centerBraided j b hb
  refine passage_action E (X := X) (Y := Y) (U := (A m.degree).obj X) (m := m)
    (inside t h j m X) (inside t h j ((L Y).toFunctor.obj m) X) ?_
  erw [h.action_braiding_app j b X Y m.degree m.obj,
    h.action_braiding_app j b Y ((A m.degree).obj X) m.degree m.obj]
  have w := congrArg (P.tag m.degree).map ((t.charge m.degree).action X Y m.obj)
  simp only [Functor.map_comp] at w
  exact w

theorem crossing_product (m n : K) (X : C) :
    (α_ m n ((F).obj X)).inv ≫ (crossing t h j (m ⊗ n) X).hom =
      m ◁ (crossing t h j n X).hom ≫ (α_ m ((F).obj ((A n.degree).obj X)) n).inv ≫
        (crossing t h j m ((A n.degree).obj X)).hom ▷ n ≫
          (α_ ((F).obj ((A m.degree).obj ((A n.degree).obj X))) m n).hom ≫
          (F).map ((actionMul D (Discrete.mk m.degree) (Discrete.mk n.degree)).hom.app X) ▷ (m ⊗ n) := by
  obtain ⟨g,x⟩ := m
  obtain ⟨l,y⟩ := n
  let m : K := (P.tag g).obj x
  let n : K := (P.tag l).obj y
  let Y := (A l).obj X
  let U := (A g).obj Y
  refine passage_product E (X := X) (Y := Y) (U := U) (V := (A (g*l)).obj X) (m := m) (n := n)
    (inside t h j m Y) (inside t h j n X) (inside t h j (m ⊗ n) X)
    ((actionMul D (Discrete.mk g) (Discrete.mk l)).hom.app X) ?_
  have d : μₗ (L Y).toFunctor (mop n) m = (P.tag (g*l)).map ((P.product g l).outer.leftIso Y x y).inv := by
    apply (cancel_epi (δₗ (L Y).toFunctor (mop n) m)).mp
    rw [Functor.LeftLinear.δₗ_comp_μₗ,h.action_right j b Y g l x y,← Functor.map_comp,
      Iso.hom_inv_id,(P.tag (g*l)).map_id]
    rfl
  erw [h.action_left j b X g l x y,h.action_left j b Y g l x y,
    h.action_right j b U g l x y,d]
  have w := congrArg (P.tag (g*l)).map (t.product_carry g l X x y)
  simp only [Functor.map_comp] at w
  erw [← P.tag_right a ((t.charge g).iso Y x).inv y,
    ← P.tag_left a x ((t.charge l).iso X y).inv] at w
  exact w

/-- Witnesses of support can be chosen independently of the tagged model. -/
def supported (m : K) {g : G} (hm : m.degree = g) (X : C) :
    m ⊗ (F).obj X ≅ (F).obj ((A g).obj X) ⊗ m := by
  subst g
  exact crossing t h j m X

theorem supported_natural {m n : K} {g : G} (hm : m.degree = g) (hn : n.degree = g)
    (f : m ⟶ n) (X : C) :
    f ▷ (F).obj X ≫ (supported t h j n hn X).hom =
      (supported t h j m hm X).hom ≫ (F).obj ((A g).obj X) ◁ f := by
  obtain ⟨a,x⟩ := m
  obtain ⟨c,y⟩ := n
  change a = g at hm
  change c = g at hn
  subst a c
  obtain ⟨u,rfl⟩ := (P.tag g).map_surjective (X := x) (Y := y) f
  exact crossing_natural t h j g u X

/-- On multiplying by a neutral object on the right, the crossing is
determined by its ordinary central braiding. -/
theorem supported_right (hb : b.Positive) (m n : K) (p : (m ⊗ n).degree = m.degree)
    (Y : C) (d : (F).obj Y ≅ n) (X : C) :
    (α_ m n ((F).obj X)).inv ≫ (supported t h j (m ⊗ n) p X).hom =
      m ◁ (d.inv ▷ (F).obj X ≫ (((Z).obj Y).2.β ((F).obj X)).hom ≫ (F).obj X ◁ d.hom) ≫
        (α_ m ((F).obj X) n).inv ≫ (crossing t h j m X).hom ▷ n ≫
          (α_ ((F).obj ((A m.degree).obj X)) m n).hom := by
  refine HalfBraiding.right_of_left ((Z).obj Y).2 (J Y m) d _ _ _
    (crossing_action t h j hb m X Y) ?_
  exact supported_natural t h j (m := (L Y).toFunctor.obj m) (n := m ⊗ n) rfl p _ X

end CompatibleReassociation
end CatLib.PicardMultiplication
