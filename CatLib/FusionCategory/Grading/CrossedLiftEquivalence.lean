/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:21:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedLift

/-! # Equivalence between action lift comparisons and homogeneous crossings

The reconstruction of the action coefficients loses no information. Its
inverse is the crossed braiding followed by the translated marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAut
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)] [CategoricalGroupAction G D]
    [TensorGroupAction k G D] {γ : FusionGrading k D G}
    (B : CrossedBraiding γ) {F : C ⥤ D} [F.Monoidal] {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
local notation "T" a:max => act D a
local notation "A" a:max => Functor.obj (BraidedAut.action L) (Discrete.mk a)
local notation "M" a:max b:max => actionMul L (Discrete.mk a) (Discrete.mk b)

namespace LiftComparison
variable (w : LiftComparison F L)

omit [IsAlgClosed k] [Fintype (SimpleClass D)] in
@[ext] theorem ext {x y : LiftComparison F L} (h : ∀ g, x.iso g = y.iso g) : x = y := by
  cases x
  cases y
  congr
  exact funext h

omit [IsAlgClosed k] [Fintype (SimpleClass D)] in
theorem delta (g : G) (X Y : C) :
    (T g).map (μ F X Y) ≫ (w.iso g).hom.app (X ⊗ Y) =
      δ (T g) (F.obj X) (F.obj Y) ≫ ((w.iso g).hom.app X ⊗ₘ (w.iso g).hom.app Y) ≫
        μ ((A g) ⋙ F) X Y := by
  let := w.monoidal g
  have t := NatTrans.IsMonoidal.tensor (τ := (w.iso g).hom) X Y
  rw [comp_μ F (T g),Category.assoc] at t
  rw [← t,δ_μ_assoc]

omit [IsAlgClosed k] [Fintype (SimpleClass D)] in
theorem product_inv (g h : G) (X : C) :
    (w.iso (g*h)).hom.app X =
      (mulIso D g h).inv.app (F.obj X) ≫ (T g).map ((w.iso h).hom.app X) ≫
        (w.iso g).hom.app ((A h).obj X) ≫ F.map ((M g h).hom.app X) := by
  rw [← w.product,Iso.inv_hom_id_app_assoc]

def toCrossing : B.LiftCrossing F L where
  iso {g m} hm X := B.cross hm (F.obj X) ≪≫ whiskerRightIso ((w.iso g).app X) m
  natural hm hn f X := B.withMap_left hm hn f _
  charge {g m} hm {X Y} f := by
    change m ◁ F.map f ≫ B.withMap hm ((w.iso g).hom.app Y) =
      B.withMap hm ((w.iso g).hom.app X) ≫ _
    rw [B.withMap_right,B.withMap_comp]
    exact congrArg (B.withMap hm) ((w.iso g).hom.naturality f)
  right {g m n} hm hn p X := B.withMap_neutral hm hn p ((w.iso g).hom.app X)
  tensor {g m} hm X Y := by
    let i := (w.iso g).hom
    change (α_ m (F.obj X) (F.obj Y)).hom ≫ m ◁ μ F X Y ≫ B.withMap hm (i.app (X ⊗ Y)) =
      B.withMap hm (i.app X) ▷ F.obj Y ≫ (α_ _ _ _).hom ≫
        _ ◁ B.withMap hm (i.app Y) ≫ (α_ _ _ _).inv ≫ μ ((A g) ⋙ F) X Y ▷ m
    erw [B.withMap_right,w.delta,reassoc_of% B.withMap_tensor hm (i.app X) (i.app Y),
      B.withMap_comp,Category.assoc]
  product {g h m n} hm hn X := by
    let i := (w.iso h).hom.app X
    let r := (w.iso g).hom.app ((A h).obj X)
    change (α_ m n (F.obj X)).inv ≫ B.withMap (γ.tensor_support hm hn) ((w.iso (g*h)).hom.app X) =
      m ◁ B.withMap hn i ≫ (α_ _ _ _).inv ≫ B.withMap hm r ▷ n ≫ (α_ _ _ _).hom ≫
        F.map ((M g h).hom.app X) ▷ (m ⊗ n)
    erw [w.product_inv,reassoc_of% B.withMap_product hm hn i r,B.withMap_comp,Category.assoc,Category.assoc]

end LiftComparison

@[ext] theorem LiftCrossing.ext {x y : B.LiftCrossing F L}
    (e : ∀ {g m} (hm : γ.component k D g m) (X : C), x.iso hm X = y.iso hm X) :
    x = y := by
  cases x
  cases y
  congr
  funext _ _ hm X
  exact e hm X

/-- Identifying the translations of a marking with a prescribed lift is
equivalent to producing compatible crossings on the homogeneous objects. -/
def liftCrossingEquiv (hf : γ.IsFaithful) :
    LiftComparison F L ≃ B.LiftCrossing F L where
  toFun x := x.toCrossing B
  invFun y := y.toComparison hf
  left_inv x := by
    apply LiftComparison.ext
    intro g
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply B.withMap_ext hf
    intro m hm
    exact (x.toCrossing B).comparisonIso_app hf g X hm
  right_inv y := by
    apply LiftCrossing.ext
    intro g m hm X
    exact Iso.ext (y.comparisonIso_app hf g X hm)

end CatLib.CrossedBraiding
