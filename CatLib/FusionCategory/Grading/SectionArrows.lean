/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:47:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedSection
public import CatLib.FusionCategory.Grading.BoundaryPassage

/-!
# Boundary action on changes of the marked pieces

A module equivalence intertwines the twisted charges exactly when its
class induces the prescribed change of action on the boundary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite PicardModule FusionCenter
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096

namespace BraidedAut.SectionIso
variable {k : Type*} [Field k] {C A B : Type*} [Category* C] [Category* A] [Category* B]
    [BraidedFusionCategory k C] {T : B ⥤ Center C ⥤ Center C}
    [∀ X, (T.obj X).Monoidal] {J : C ⥤ Center C} [J.Monoidal]
    {E : B ⥤ BraidedAut k C} (s : SectionIso T J E)
    {F H : A ⥤ B} {D : A ⥤ BraidedAut k C}
    (i : D ≅ F ⋙ E) (j : D ≅ H ⋙ E) (X : A) (f : F.obj X ⟶ H.obj X)
local notation "U" => forget k C

theorem onAction_natural_iff [IsIso f] [J.Faithful] [(T.obj (H.obj X)).Faithful] :
    (∀ Z, (T.map f).app (J.obj (((action D).obj X).obj Z)) ≫
      (s.onAction j X).hom.app Z = (s.onAction i X).hom.app Z) ↔
      i.hom.app X ≫ E.map f = j.hom.app X := by
  rw [← (U).map_injective.eq_iff,Functor.map_comp,NatTrans.ext_iff,funext_iff]
  apply forall_congr'
  intro Z
  let a := ((U).map (i.hom.app X)).app Z
  let b := ((U).map (j.hom.app X)).app Z
  let H' := T.obj (H.obj X)
  change (T.map f).app (J.obj (((action D).obj X).obj Z)) ≫
      H'.map (J.map b) ≫ (s.iso (H.obj X)).hom.app Z =
    (T.obj (F.obj X)).map (J.map a) ≫ (s.iso (F.obj X)).hom.app Z ↔
      a ≫ ((action E).map f).app Z = b
  erw [← s.natural f Z,(T.map f).naturality_assoc (J.map a),← H'.map_comp_assoc,← J.map_comp,
    cancel_epi,cancel_mono,H'.map_injective.eq_iff,J.map_injective.eq_iff,eq_comm]

end BraidedAut.SectionIso

namespace PicardMultiplication.NeutralCharge.Positive
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P Q : PicardMultiplication k G C} {b : P.NeutralCharge} {c : Q.NeutralCharge}
    (hb : b.Positive) (hc : c.Positive)
    (nd : IsMugerNondegenerate C) {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (i : D ≅ hb.action ⋙ (boundaryEquivalence k C nd).functor)
    (j : D ≅ hc.action ⋙ (boundaryEquivalence k C nd).functor)
local notation "S₀" a:max => picard b hb a
local notation "S₁" a:max => picard c hc a
local notation "A₀" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)
local notation "R" => reverseBraided (A := C)
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)

omit [D.Monoidal] in
theorem sectionCharge_iff (g : G) (e : ModuleEquivalence C (S₀ g).carrier (S₁ g).carrier) :
    (∀ X (m : (P.piece g).carrier), μₗ e.toFunctor X m ≫
      e.toFunctor.map ((hb.sectionCharge nd i g).iso X m).hom =
      ((hc.sectionCharge nd j g).iso X (e.toFunctor.obj m)).hom ≫
        μₗ e.toFunctor ((A₀ g).obj X) m) ↔
    i.hom.app (Discrete.mk g) ≫ (E).map (ofEquivalence e) = j.hom.app (Discrete.mk g) := by
  let F := hb.action
  let H := hc.action
  have : ((transportFunctor.{u,u+1} k C).obj (H.obj (Discrete.mk g))).Faithful := by infer_instance
  rw [← (negativeSection nd).onAction_natural_iff (F := F) (H := H) i j (Discrete.mk g) (ofEquivalence e)]
  apply forall_congr'
  intro X
  let Z := (R).obj ((A₀ g).obj X)
  refine Iff.trans ?_
    (translate_negative_iff.{u,u+1} e Z ((R).obj X)
      ((hb.sectionAt nd i g).hom.app X) ((hc.sectionAt nd j g).hom.app X))
  apply forall_congr'
  intro m
  exact inverse_square.{u,u+1} e (X := X) (Y := (A₀ g).obj X)
    ((S₀ g).boundaryCrossing (hb.sectionAt nd i g) X m)
    ((S₁ g).boundaryCrossing (hc.sectionAt nd j g) X (e.toFunctor.obj m))

end PicardMultiplication.NeutralCharge.Positive
end CatLib
