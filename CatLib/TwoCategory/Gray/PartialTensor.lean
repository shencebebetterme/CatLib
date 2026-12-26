/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:03:36 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Tensor

/-! # Restricting the associativity and unit laws of a Gray monoid

A fixed object acts as a strict functor on each hom category. Unit and associativity
hold for the whole action, including its values on 2-cells. Heterogeneous equality
accounts for the object equalities at the two ends of the hom categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B]

/-- Restrict an equality of pseudofunctors along any family of parallel arrows. -/
theorem restrict_mapFunctor {C D : Type*} [Bicategory C] [Category* D]
    {F H : C ⥤ᵖ B} (e : F = H) {X Y : C} (J : D ⥤ (X ⟶ Y)) :
    HEq (J ⋙ F.mapFunctor X Y) (J ⋙ H.mapFunctor X Y) := by
  subst H
  rfl

namespace MonoidStructure
variable [Strict B] (G : MonoidStructure B)

/-- Left tensoring on the hom category. -/
abbrev leftAction (A X Y : B) := (G.tensoringLeft A).mapFunctor X Y

/-- Right tensoring on the hom category. -/
abbrev rightAction (A X Y : B) := (G.tensoringRight A).mapFunctor X Y

theorem leftAction_unit (X Y : B) : HEq (G.leftAction G.unit X Y) (𝟭 (X ⟶ Y)) :=
  restrict_mapFunctor G.left (X := X) (Y := Y) (𝟭 _)

theorem rightAction_unit (X Y : B) : HEq (G.rightAction G.unit X Y) (𝟭 (X ⟶ Y)) :=
  restrict_mapFunctor G.right (X := X) (Y := Y) (𝟭 _)

/-- Product of two left actions. -/
theorem leftAction_leftAction (A A' X Y : B) :
    HEq (G.leftAction A' X Y ⋙ G.leftAction A (G.obj A' X) (G.obj A' Y))
      (G.leftAction (G.obj A A') X Y) := by
  let J : (X ⟶ Y) ⥤ (((A,A'),X) ⟶ ((A,A'),Y)) :=
    Functor.prod' ((Functor.const _).obj (𝟙 (A,A'))) (𝟭 _)
  refine (restrict_mapFunctor G.assoc.symm (X := ((A,A'),X)) (Y := ((A,A'),Y)) J).trans ?_
  apply heq_of_eq
  let K (t : G.obj A A' ⟶ G.obj A A') : (X ⟶ Y) ⥤ (G.obj (G.obj A A') X ⟶ G.obj (G.obj A A') Y) :=
    Functor.prod' ((Functor.const _).obj t) (𝟭 _) ⋙
      G.tensor.mapFunctor (G.obj A A',X) (G.obj A A',Y)
  trans K (G.map (𝟙 A) (𝟙 A'))
  · refine Functor.hext (fun _ => rfl) ?_
    intro f g α
    apply heq_of_eq
    exact congrArg (fun η : G.map (𝟙 A) (𝟙 A') ⟶ G.map (𝟙 A) (𝟙 A') =>
      G.tensor.map₂ (a := (G.obj A A', X)) (b := (G.obj A A', Y))
        (f := (G.map (𝟙 A) (𝟙 A'), f)) (g := (G.map (𝟙 A) (𝟙 A'), g))
        (η ×ₘ α)) (G.tensor.map₂_id (𝟙 (A,A')))
  · rw [G.map_id_id]
    rfl

/-- Product of two right actions. -/
theorem rightAction_rightAction (A A' X Y : B) :
    HEq (G.rightAction A X Y ⋙ G.rightAction A' (G.obj X A) (G.obj Y A))
      (G.rightAction (G.obj A A') X Y) := by
  let J : (X ⟶ Y) ⥤ (((X,A),A') ⟶ ((Y,A),A')) :=
    Functor.prod' (Functor.prod' (𝟭 _) ((Functor.const _).obj (𝟙 A)))
      ((Functor.const _).obj (𝟙 A'))
  refine (restrict_mapFunctor G.assoc (X := ((X,A),A')) (Y := ((Y,A),A')) J).trans ?_
  apply heq_of_eq
  let K (t : G.obj A A' ⟶ G.obj A A') : (X ⟶ Y) ⥤ (G.obj X (G.obj A A') ⟶ G.obj Y (G.obj A A')) :=
    Functor.prod' (𝟭 _) ((Functor.const _).obj t) ⋙
      G.tensor.mapFunctor (X,G.obj A A') (Y,G.obj A A')
  trans K (G.map (𝟙 A) (𝟙 A'))
  · refine Functor.hext (fun _ => rfl) ?_
    intro f g α
    apply heq_of_eq
    exact congrArg (fun η : G.map (𝟙 A) (𝟙 A') ⟶ G.map (𝟙 A) (𝟙 A') =>
      G.tensor.map₂ (a := (X,G.obj A A')) (b := (Y,G.obj A A'))
        (f := (f, G.map (𝟙 A) (𝟙 A'))) (g := (g, G.map (𝟙 A) (𝟙 A')))
        (α ×ₘ η)) (G.tensor.map₂_id (𝟙 (A,A')))
  · rw [G.map_id_id]
    rfl

/-- Actions on opposite sides commute by the same associativity law. -/
theorem leftAction_rightAction (A A' X Y : B) :
    HEq (G.rightAction A' X Y ⋙ G.leftAction A (G.obj X A') (G.obj Y A'))
      (G.leftAction A X Y ⋙ G.rightAction A' (G.obj A X) (G.obj A Y)) := by
  let J : (X ⟶ Y) ⥤ (((A,X),A') ⟶ ((A,Y),A')) :=
    Functor.prod' (Functor.prod' ((Functor.const _).obj (𝟙 A)) (𝟭 _))
      ((Functor.const _).obj (𝟙 A'))
  exact restrict_mapFunctor G.assoc.symm (X := ((A,X),A')) (Y := ((A,Y),A')) J

end MonoidStructure
end CatLib.TwoCategory.Gray
