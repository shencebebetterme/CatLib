/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:52:25 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Actions

/-! # Pasting tensor diagrams in a Gray monoid

The strict laws of a Gray monoid identify entire tensor pseudofunctors.
On 1-cells they give commuting squares with the corresponding object
equalities. The two orders of contraction in a disjoint pair of slots
remain related by the Gray interchanger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B]

/-- An equality of pseudofunctors identifies their maps by transport. -/
theorem transport_map {C : Type*} [Bicategory C] {F H : C ⥤ᵖ B} (w : F = H)
    {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ eqToHom (congrArg (fun K : C ⥤ᵖ B => K.obj Y) w) =
      eqToHom (congrArg (fun K : C ⥤ᵖ B => K.obj X) w) ≫ H.map f := by
  subst H
  simp

namespace MonoidStructure
variable (G : MonoidStructure B) {A A' B₁ B₂ X Y Z : B}

/-- Object product `X ⊗ Y` in the Gray monoid. -/
abbrev obj (X Y : B) : B := G.tensor.obj (X,Y)

/-- Tensoring a 1-cell by a fixed object on the left. -/
abbrev L (A : B) (f : X ⟶ Y) : G.obj A X ⟶ G.obj A Y := G.map (𝟙 A) f

/-- Tensoring a 1-cell by a fixed object on the right. -/
abbrev R (f : X ⟶ Y) (A : B) : G.obj X A ⟶ G.obj Y A := G.map f (𝟙 A)

/-- The strict reassociation as an identity transport. -/
abbrev α (A X Y : B) : G.obj (G.obj A X) Y ⟶ G.obj A (G.obj X Y) :=
  eqToHom (G.assoc_obj A X Y)

theorem map_assoc (f : A ⟶ A') (g : B₁ ⟶ B₂) (h : X ⟶ Y) :
    G.map (G.map f g) h ≫ G.α A' B₂ Y =
      G.α A B₁ X ≫ G.map f (G.map g h) :=
  transport_map G.assoc (show ((A,B₁),X) ⟶ ((A',B₂),Y) from ((f,g),h))

theorem map_left (f : X ⟶ Y) :
    G.L G.unit f ≫ eqToHom (G.left_obj Y) = eqToHom (G.left_obj X) ≫ f :=
  transport_map G.left f

theorem map_right (f : X ⟶ Y) :
    G.R f G.unit ≫ eqToHom (G.right_obj Y) = eqToHom (G.right_obj X) ≫ f :=
  transport_map G.right f

@[simp] theorem map_id_id (X Y : B) : G.map (𝟙 X) (𝟙 Y) = 𝟙 (G.obj X Y) :=
  (G.cubical.normal (X,Y)).choose

theorem L_comp (A : B) (f : X ⟶ Y) (g : Y ⟶ Z) :
    G.L A (f ≫ g) = G.L A f ≫ G.L A g := (G.tensoringLeft A).map_comp f g

theorem R_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : B) :
    G.R (f ≫ g) A = G.R f A ≫ G.R g A := (G.tensoringRight A).map_comp f g

theorem L_eq (A : B) (p : X = Y) : G.L A (eqToHom p) = eqToHom (congrArg (G.obj A) p) :=
  G.map_eqToHom rfl p

theorem R_eq (p : X = Y) (A : B) :
    G.R (eqToHom p) A = eqToHom (congrArg (fun U => G.obj U A) p) :=
  G.map_eqToHom p rfl

/-- Slide a 1-cell in the first slot past reassociation. -/
theorem RR (f : X ⟶ Y) (A Z : B) :
    G.R (G.R f A) Z ≫ G.α Y A Z = G.α X A Z ≫ G.R f (G.obj A Z) := by
  simpa only [R, map_id_id] using G.map_assoc f (𝟙 A) (𝟙 Z)

/-- Slide a 1-cell in the middle slot past reassociation. -/
theorem RL (A : B) (f : X ⟶ Y) (Z : B) :
    G.R (G.L A f) Z ≫ G.α A Y Z = G.α A X Z ≫ G.L A (G.R f Z) :=
  G.map_assoc (𝟙 A) f (𝟙 Z)

/-- Slide a 1-cell in the last slot past reassociation. -/
theorem LL (A Z : B) (f : X ⟶ Y) :
    G.L (G.obj A Z) f ≫ G.α A Z Y = G.α A Z X ≫ G.L A (G.L Z f) := by
  simpa only [L, map_id_id] using G.map_assoc (𝟙 A) (𝟙 Z) f

end MonoidStructure

/-- Paste a 2-isomorphism after an input wire, identifying endpoints
by the strict 1-cell equations. -/
def pre {W X Y : B} (b : W ⟶ X) {s t : X ⟶ Y} (e : s ≅ t)
    {u v : W ⟶ Y} (p : u = b ≫ s) (q : v = b ≫ t) : u ≅ v :=
  eqToIso p ≪≫ whiskerLeftIso b e ≪≫ eqToIso q.symm

/-- Paste a 2-isomorphism before an output wire, identifying endpoints
by the strict 1-cell equations. -/
def post {W X Y : B} {s t : W ⟶ X} (e : s ≅ t) (b : X ⟶ Y)
    {u v : W ⟶ Y} (p : u = s ≫ b) (q : v = t ≫ b) : u ≅ v :=
  eqToIso p ≪≫ whiskerRightIso e b ≪≫ eqToIso q.symm

end CatLib.TwoCategory.Gray
