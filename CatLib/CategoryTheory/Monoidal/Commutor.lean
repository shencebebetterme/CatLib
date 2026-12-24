/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:18:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FormalUnit
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Mac Lane's commutativity constraints

Involutivity and one hexagon imply both hexagons. These equations survive
the adjunction of a formal unit. With a specified left identity constraint,
the second diagram of (5.3) supplies the triangle for the derived right
constraint. See Mac Lane, *Natural associativity and commutativity*, §§4–5.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (A : TensorReassociation C)

/-- A natural commutation map, before imposing any coherence laws. -/
structure Commutor where
  β (X Y : C) : A.tensor X Y ≅ A.tensor Y X
  natural {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    A.map f g ≫ (β Y V).hom = (β X U).hom ≫ A.map g f

namespace Commutor
variable {A} (s : A.Commutor)

/-- Mac Lane (4.2). -/
def Involutive : Prop := ∀ X Y, (s.β X Y).hom ≫ (s.β Y X).hom = 𝟙 _

/-- Mac Lane (4.5), oriented as in Mathlib. -/
def Hexagon : Prop :=
  ∀ X Y Z, A.α X Y Z ≫ (s.β X (A.tensor Y Z)).hom ≫ A.α Y Z X =
    A.right (s.β X Y).hom Z ≫ A.α Y X Z ≫ A.left Y (s.β X Z).hom

variable {K : C} (L : A.tensorLeft K ≅ 𝟭 C)

/-- Mac Lane (5.4). -/
def rightIdentity : A.tensorRight K ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => s.β X K ≪≫ L.app X) (by
    intro X Y f
    change A.map f (𝟙 K) ≫ (s.β Y K).hom ≫ L.hom.app Y =
      ((s.β X K).hom ≫ L.hom.app X) ≫ f
    rw [← Category.assoc, s.natural, Category.assoc, Category.assoc]
    exact congrArg ((s.β X K).hom ≫ ·) (L.hom.naturality f))

/-- The triangle in the second part of (5.3). -/
def Triangle : Prop :=
  ∀ X Y, A.α X K Y ≫ A.left X (L.hom.app Y) =
    A.right ((s.β X K).hom ≫ L.hom.app X) Y

/-- The other two identity equations (5.2) and (5.3). -/
def UnitEquations : Prop :=
  ((s.β K K).hom ≫ L.hom.app K = L.hom.app K) ∧
    ∀ X Y, A.α K X Y ≫ L.hom.app (A.tensor X Y) = A.right (L.hom.app X) Y

/-- The two constraints with precisely the required tensor and unit. -/
def lr (h : s.Triangle L) : A.LR K := ⟨L, s.rightIdentity L, h⟩

/-- Two of Mac Lane's identity equations follow from the triangle. -/
theorem unitEquations [A.Coherent] (h : s.Triangle L) : s.UnitEquations L :=
  ⟨(s.lr L h).self.symm, (s.lr L h).left_tensor⟩

open MonoidalCategory in
/-- Invert the forward hexagon, then use involutivity to reverse the crossings. -/
@[instance_reducible] def symmetric [A.Coherent] (U : A.LR K)
    (hs : s.Involutive) (hh : s.Hexagon) :
    letI := U.monoidal
    SymmetricCategory C := by
  letI := U.monoidal
  refine {
    braiding := s.β
    braiding_naturality_left := fun f Z => s.natural f (𝟙 Z)
    braiding_naturality_right := fun X _ _ f => s.natural (𝟙 X) f
    symmetry := hs
    hexagon_forward := hh
    hexagon_reverse := ?_ }
  intro X Y Z
  have inv (S T : C) : (s.β S T).inv = (s.β T S).hom := (Iso.inv_ext' (hs S T)).symm
  have eq : (α_ Z X Y) ≪≫ s.β Z (X ⊗ Y) ≪≫ (α_ X Y Z) =
      whiskerRightIso (s.β Z X) Y ≪≫ (α_ X Z Y) ≪≫ whiskerLeftIso X (s.β Z Y) :=
    Iso.ext (hh Z X Y)
  have hi := congrArg Iso.inv eq
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, inv, Category.assoc] at hi
  exact hi

section Extension
open FormalUnit

/-- Commute the new unit by the identity. -/
def withUnit : (x y : FormalUnit C) → FormalUnit.tensor A x y ≅ FormalUnit.tensor A y x
  | .one, .one => Iso.refl _
  | .one, .of _ => Iso.refl _
  | .of _, .one => Iso.refl _
  | .of x, .of y => (inclusion C).mapIso (s.β x y)

variable (i : ∀ X Y Z, IsIso (A.α X Y Z))

def extend : (FormalUnit.extend A i).Commutor where
  β := s.withUnit
  natural f g := by
    cases f <;> cases g <;> first | rfl | exact congrArg ExtensionHom.of (s.natural _ _) |
      exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem extend_involutive (h : s.Involutive) : (s.extend i).Involutive := by
  intro X Y
  cases X <;> cases Y <;> first | rfl | exact congrArg ExtensionHom.of (h _ _) |
    exact Category.comp_id _

theorem extend_hexagon (h : s.Hexagon) : (s.extend i).Hexagon := by
  intro X Y Z
  cases X <;> cases Y <;> cases Z <;>
    simp only [TensorReassociation.left, TensorReassociation.right, extend, withUnit,
      FormalUnit.extend, reassociate, FormalUnit.tensor, inclusion, Functor.mapIso_hom,
      asIso_hom, Iso.refl_hom, id_of, show 𝟙 (one : FormalUnit C) = ExtensionHom.one from rfl,
      FormalUnit.map, of_comp, A.map_id, Category.comp_id, Category.id_comp]
  exact congrArg ExtensionHom.of (h _ _ _)

end Extension
end Commutor
end CatLib.TensorReassociation
