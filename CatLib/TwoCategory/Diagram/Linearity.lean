/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:23:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Marking
public import CatLib.TwoCategory.Diagram.Lift
public import CatLib.TwoCategory.Linear

/-! # Linearity of lifted diagrams

At a pair of vertices the naturality squares assemble to an isomorphism
of functors on hom categories. It detects additivity and scalar linearity
when postcomposition with the comparison at the target vertex is faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {A B J : Type*} [Bicategory A] [Bicategory B] [Bicategory J]
  {F : A ⥤ᵖ B} {L : J ⥤ᵖ A} {T : J ⥤ᵖ B} (η : L.comp F ⟶ T) (i j : J)

/-- The naturality square as an isomorphism of ordinary functors. -/
def homSquare :
    L.mapFunctor i j ⋙ F.mapFunctor _ _ ⋙ postcomp _ (η.app j) ≅
      T.mapFunctor i j ⋙ precomp _ (η.app i) :=
  NatIso.ofComponents η.naturality (fun f => η.naturality_naturality f)

variable [∀ x y : A, Preadditive (x ⟶ y)] [∀ x y : B, Preadditive (x ⟶ y)]
  [∀ x y : J, Preadditive (x ⟶ y)]

theorem additive_of_comparison [LocallyAdditive B]
    [(F.mapFunctor (L.obj i) (L.obj j)).Faithful]
    [(postcomp (F.obj (L.obj i)) (η.app j)).Faithful]
    [(F.mapFunctor (L.obj i) (L.obj j)).Additive] [(T.mapFunctor i j).Additive] :
    (L.mapFunctor i j).Additive := by
  let K := F.mapFunctor (L.obj i) (L.obj j) ⋙ postcomp _ (η.app j)
  let : (L.mapFunctor i j ⋙ K).Additive := Functor.additive_of_iso (homSquare η i j).symm
  exact Functor.additive_of_comp_faithful _ K

variable (k : Type*) [Semiring k]
theorem linear_of_comparison
    [∀ x y : A, Linear k (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)]
    [∀ x y : J, Linear k (x ⟶ y)] [LocallyLinear k B]
    [(F.mapFunctor (L.obj i) (L.obj j)).Faithful]
    [(postcomp (F.obj (L.obj i)) (η.app j)).Faithful]
    [(F.mapFunctor (L.obj i) (L.obj j)).Linear k] [(T.mapFunctor i j).Linear k] :
    (L.mapFunctor i j).Linear k := by
  let K := F.mapFunctor (L.obj i) (L.obj j) ⋙ postcomp _ (η.app j)
  let : (L.mapFunctor i j ⋙ K).Linear k := Functor.linear_of_iso k (homSquare η i j).symm
  exact linear_of_comp_faithful k _ K

variable (F T) [∀ x y, (F.mapFunctor x y).IsEquivalence]
  (p : J → A) (e : ∀ a, Bicategory.Equivalence (F.obj (p a)) (T.obj a))

instance lift_additive [LocallyAdditive B]
    [(F.mapFunctor (p i) (p j)).Additive] [(T.mapFunctor i j).Additive] :
    ((lift F T p e).mapFunctor i j).Additive := by
  let : (postcomp (F.obj ((lift F T p e).obj i)) ((comparison F T p e).app j)).IsEquivalence :=
    (postcompEquivalence (e j) _).isEquivalence_functor
  let : (F.mapFunctor ((lift F T p e).obj i) ((lift F T p e).obj j)).Additive :=
    inferInstanceAs (F.mapFunctor (p i) (p j)).Additive
  exact additive_of_comparison (comparison F T p e) i j

instance lift_linear
    [∀ x y : A, Linear k (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)]
    [∀ x y : J, Linear k (x ⟶ y)] [LocallyLinear k B]
    [(F.mapFunctor (p i) (p j)).Linear k] [(T.mapFunctor i j).Linear k] :
    ((lift F T p e).mapFunctor i j).Linear k := by
  let : (postcomp (F.obj ((lift F T p e).obj i)) ((comparison F T p e).app j)).IsEquivalence :=
    (postcompEquivalence (e j) _).isEquivalence_functor
  let : (F.mapFunctor ((lift F T p e).obj i) ((lift F T p e).obj j)).Linear k :=
    inferInstanceAs (Functor.Linear k (F.mapFunctor (p i) (p j)))
  exact linear_of_comparison (comparison F T p e) i j k

end CatLib.TwoCategory.Diagram
