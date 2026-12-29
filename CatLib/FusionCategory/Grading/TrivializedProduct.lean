/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:37:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductScalar
public import CatLib.FusionCategory.Grading.ProductAssociators

/-!
# Trivializing the component equivalences of a product comparison

A choice of bimodule isomorphism to the identity on each piece yields
an automorphism of each balanced product. This reduces the comparison
of two associators to the equivalence relation by balanced tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u

section
variable {C : Type*} [Category* C] (T : TensorReassociation C)
local notation "m" => T.tensor
local notation "f" => T.map

/-- Pass a tensor comparison through a trivialization of its underlying functor. -/
theorem TensorReassociation.trivialize_square (F : C ⥤ C)
    (j : ∀ X Y, F.obj (m X Y) ⟶ m (F.obj X) (F.obj Y))
    (e : ∀ X, F.obj X ≅ X) (t : ∀ X Y, m X Y ⟶ m X Y)
    (p : ∀ X Y, (e (m X Y)).hom ≫ t X Y = j X Y ≫ f (e X).hom (e Y).hom)
    (X Y Z : C) (a : m (m X Y) Z ⟶ m X (m Y Z))
    (h : F.map a ≫ (e (m X (m Y Z))).hom = (e (m (m X Y) Z)).hom ≫ a)
    (w : F.map a ≫ j X (m Y Z) ≫ T.left (F.obj X) (j Y Z) =
        j (m X Y) Z ≫ T.right (j X Y) (F.obj Z) ≫ T.α (F.obj X) (F.obj Y) (F.obj Z)) :
    t (m X Y) Z ≫ T.right (t X Y) Z ≫ T.α X Y Z =
      a ≫ t X (m Y Z) ≫ T.left X (t Y Z) := by
  have l : f (e X).hom (e (m Y Z)).hom ≫ T.left X (t Y Z) =
      T.left (F.obj X) (j Y Z) ≫ f (e X).hom (f (e Y).hom (e Z).hom) := by
    rw [TensorReassociation.left,TensorReassociation.left,T.map_comp,T.map_comp,
      Category.comp_id,Category.id_comp,p]
  have r : f (e (m X Y)).hom (e Z).hom ≫ T.right (t X Y) Z =
      T.right (j X Y) (F.obj Z) ≫ f (f (e X).hom (e Y).hom) (e Z).hom := by
    rw [TensorReassociation.right,TensorReassociation.right,T.map_comp,T.map_comp,
      Category.comp_id,Category.id_comp,p]
  apply (cancel_epi (e (m (m X Y) Z)).hom).mp
  rw [← reassoc_of% h,reassoc_of% p,reassoc_of% p,l,reassoc_of% r,T.naturality,
    reassoc_of% w]

end

namespace PicardMultiplication.ProductIso
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (j : P.ProductIso P)
    (e : ∀ g, (j.J g).functor ≅ BimoduleFunctor.id B B (P.piece g).carrier)

def trivialized : P.BalancedTensorator := by
  let h (g l : G) :=
    let t := (P.product g l).outer
    (((BalancedBifunctor.isLinearIso_of_trivialization t (e (g*l)).symm).trans
      (j.linear g l)).trans (t.precomposeIso (e g) (e l)).property).trans t.precomposeId.property
  exact { iso := fun g l => (⟨_,h g l⟩ : ((P.product g l).outer).LinearIso _).val
          left := fun g l => (h g l).left
          right := fun g l m n c => (h g l).right c m n }

theorem trivialized_app (g l : G) (m : (P.piece g).carrier) (n : (P.piece l).carrier) :
    (e (g*l)).hom.hom.app ((P.product g l).tensor.obj.toFunctor.obj (m,n)) ≫
        ((j.trivialized e).iso g l).hom.hom.app (m,n) =
      (j.app g l m n).hom ≫ (P.product g l).tensor.obj.toFunctor.map
        ((e g).hom.hom.app m ×ₘ (e l).hom.hom.app n) := by
  let a := BimoduleFunctor.forget.mapIso (e (g*l))
  let x := (P.product g l).tensor.obj.toFunctor.obj (m,n)
  change a.hom.app x ≫ (((a.inv.app x ≫ (j.app g l m n).hom) ≫ _) ≫ 𝟙 _) = _
  rw [Category.comp_id,Category.assoc,Iso.hom_inv_id_app_assoc]
  rfl

def componentIso (X : P.Homogeneous) : j.total.obj X ≅ X :=
  (P.tag X.degree).mapIso ((BimoduleFunctor.forget.mapIso (e X.degree)).app X.obj)

theorem componentIso_natural {X Y : P.Homogeneous} (f : X ⟶ Y) :
    j.total.map f ≫ (j.componentIso e Y).hom = (j.componentIso e X).hom ≫ f := by
  induction f using OrthogonalSum.hom_induction with
  | zero => rw [Functor.map_zero,Limits.zero_comp,Limits.comp_zero]
  | @single g x y f =>
    rw [j.total_map]
    exact (Functor.map_comp (P.tag g) _ _).symm.trans
      ((congrArg (P.tag g).map ((e g).hom.hom.naturality f)).trans (Functor.map_comp _ _ _))

theorem componentIso_tensor (a : P.Reassociation) (X Y : P.Homogeneous) :
    (j.componentIso e (P.products.obj X Y)).hom ≫ (j.trivialized e).app X Y =
      (j.tensorator X Y).hom ≫ (P.comparisons a).reassociation.map
        (j.componentIso e X).hom (j.componentIso e Y).hom := by
  obtain ⟨g,x⟩ := X
  obtain ⟨l,y⟩ := Y
  have q := congrArg (P.tag (g*l)).map (j.trivialized_app e g l x y)
  rw [Functor.map_comp,Functor.map_comp,← P.presentation_map a] at q
  exact q

theorem classOf_eq_of_trivialized (a b : P.CoherentReassociation)
    (w : j.Intertwines a.val b.val) (e : ∀ g, (j.J g).functor ≅ BimoduleFunctor.id B B (P.piece g).carrier) :
    a.classOf = b.classOf := by
  refine ((CoherentReassociation.classOf_eq_iff_balanced _ _).mpr ⟨j.trivialized e,?_⟩).symm
  intro X Y Z
  let T := (P.comparisons b.val).reassociation
  have q := T.trivialize_square j.total (fun x y => (j.tensorator x y).hom) (j.componentIso e)
    (j.trivialized e).app (j.componentIso_tensor e b.val) X Y Z _
    (j.componentIso_natural e _) (j.tensorator_compat a.val b.val w X Y Z)
  erw [(j.trivialized e).naturality_assoc ((j.trivialized e).app X Y) (𝟙 Z),
    (j.trivialized e).naturality (𝟙 X) ((j.trivialized e).app Y Z)]
  exact q

end PicardMultiplication.ProductIso
end CatLib
