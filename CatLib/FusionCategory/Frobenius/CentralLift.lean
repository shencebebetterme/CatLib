/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:55:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorLift
public import CatLib.FusionCategory.Frobenius.PresentedRows

/-! # Lifting the diagonal pairs through the recoupled center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k R]
    (S : DeligneTensorProduct.{0,1} k D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear k]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations k (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
local notation "J" => T.tensor.obj

abbrev base : D ⥤ C := e.functor ⋙ Center.forget C

def back (A : Center C) : (base e).obj (e.inverse.obj A) ≅ A.1 :=
  (Center.forget C).mapIso (e.counitIso.app A)

omit [IsAlgClosed k] [CharZero k] [FusionCategory k D] [e.functor.Linear k] in
theorem back_natural {A B : Center C} (f : A ⟶ B) :
    (base e).map (e.inverse.map f) ≫ (back e B).hom = (back e A).hom ≫ f.f :=
  congrArg (fun g => g.f) (e.counitIso.hom.naturality f)

abbrev forget : P.Obj ⥤ E :=
  ExteriorFunctor.descend S T (base e) P

variable {A B Z U : Center C}
    (x : SumFrame L (e.inverse.obj A)) (y : SumFrame L (e.inverse.obj B))
    (z : SumFrame L (e.inverse.obj Z)) (u : SumFrame L (e.inverse.obj U))

def image : (forget S T e P).obj (ExteriorFunctor.pair S x y P) ≅ (J).obj (A.1,mop B.1) :=
  ExteriorFunctor.image S T (base e) x y P ≪≫
    (J).mapIso ((back e A).prod (back e B).mop)

def lift (f : A ⟶ B) (g : Z ⟶ U) :
    ExteriorFunctor.pair S x z P ⟶ ExteriorFunctor.pair S y u P :=
  ExteriorFunctor.lift S x y z u P (e.inverse.map f) (e.inverse.map g)

omit [IsAlgClosed k] [CharZero k] in
theorem natural (f : A ⟶ B) (g : Z ⟶ U) :
    (forget S T e P).map (lift S e P x y z u f g) ≫ (image S T e P y u).hom =
      (image S T e P x z).hom ≫ (J).map (f.f ×ₘ g.f.mop) := by
  have h := ExteriorFunctor.natural S T (base e) x y z u P (e.inverse.map f) (e.inverse.map g)
  have eq (V W : Center C) :
      ((J).mapIso ((back e V).prod (back e W).mop)).hom =
        exteriorMap T (back e V).hom (back e W).hom := rfl
  rw [image,image,Iso.trans_hom,Iso.trans_hom,eq,eq,lift,← Category.assoc,h,Category.assoc,
    Category.assoc,exteriorMap_comp,back_natural,back_natural]
  exact congrArg (_ ≫ ·) (exteriorMap_comp T (back e A).hom (back e Z).hom f.f g.f).symm

end CatLib.Frobenius.CentralLift
