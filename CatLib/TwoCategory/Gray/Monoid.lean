/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:16:05 +08:00
-/
module

public import CatLib.TwoCategory.Gray.EckmannHilton

/-! # Gray monoids as cubical tensor pseudofunctors

We use a strict underlying bicategory and strict unit and associativity
laws on **pseudofunctors**. Thus those laws hold also on 2-cells and
compositors. Tensor is cubical in the convention of Bourke–Gurski,
*The Gray tensor product via factorisation*, Definition 3.6
(https://arxiv.org/abs/1508.07789). The compositor is an identity when
the first arrow of the first factor or the second arrow of the second
factor is an identity. The other interchange need not be trivial.

The strict unit laws give the unit comparisons used in Eckmann–Hilton
by restricting to endomorphisms and changing the base object along
`I ⊗ I = I`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod MonoidalCategory
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B]

/-- Pair two pseudofunctors with the same source. -/
def pair {A : Type*} [Bicategory A] (F G : A ⥤ᵖ B) : A ⥤ᵖ B × B where
  obj X := (F.obj X, G.obj X)
  map f := (F.map f, G.map f)
  map₂ η := F.map₂ η ×ₘ G.map₂ η
  map₂_id f := Prod.ext (F.map₂_id f) (G.map₂_id f)
  map₂_comp η θ := Prod.ext (F.map₂_comp η θ) (G.map₂_comp η θ)
  mapId X := (F.mapId X).prod (G.mapId X)
  mapComp f g := (F.mapComp f g).prod (G.mapComp f g)
  map₂_whisker_left f _ _ η := Prod.ext (F.map₂_whisker_left f η) (G.map₂_whisker_left f η)
  map₂_whisker_right η h := Prod.ext (F.map₂_whisker_right η h) (G.map₂_whisker_right η h)
  map₂_associator f g h := Prod.ext (F.map₂_associator f g h) (G.map₂_associator f g h)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f) (G.map₂_left_unitor f)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f) (G.map₂_right_unitor f)

/-- A 2-isomorphism that is an identity after identifying its two ends. -/
def IsIdentity {A : Type*} [Category* A] {X Y : A} (i : X ≅ Y) : Prop :=
  ∃ p : X = Y, i = eqToIso p

/-- Normality and the two cubical axioms for a binary pseudofunctor. -/
structure Cubical (T : B × B ⥤ᵖ B) : Prop where
  /-- Normality of the tensor pseudofunctor. -/
  normal (X : B × B) : IsIdentity (T.mapId X)
  /-- The first input of the earlier arrow is an identity. -/
  fst {a b c d e : B} (f : b ⟶ c) (g : a ⟶ d) (h : c ⟶ e) :
    IsIdentity (T.mapComp (a := (a,b)) (b := (a,c)) (c := (d,e)) (𝟙 a,f) (g,h))
  /-- The second input of the later arrow is an identity. -/
  snd {a b c d e : B} (f : a ⟶ c) (g : b ⟶ d) (h : c ⟶ e) :
    IsIdentity (T.mapComp (a := (a,b)) (b := (c,d)) (c := (e,d)) (f,g) (h,𝟙 d))

open Bicategory.Prod

/-- The tensor pseudofunctor `((X,Y),Z) ↦ (X ⊗ Y) ⊗ Z`. -/
def tensorLeft (T : B × B ⥤ᵖ B) : (B × B) × B ⥤ᵖ B :=
  (pair (((fst (B × B) B).toPseudofunctor).comp T)
    (snd (B × B) B).toPseudofunctor).comp T

/-- The tensor pseudofunctor `((X,Y),Z) ↦ X ⊗ (Y ⊗ Z)`. -/
def tensorRight (T : B × B ⥤ᵖ B) : (B × B) × B ⥤ᵖ B :=
  let P := (fst (B × B) B).toPseudofunctor
  (pair (P.comp (fst B B).toPseudofunctor)
    ((pair (P.comp (snd B B).toPseudofunctor) (snd (B × B) B).toPseudofunctor).comp T)).comp T

/-- A semistrict monoidal 2-category in cubical pseudofunctor form. -/
structure MonoidStructure (B : Type u) [Bicategory.{w,v} B] [Bicategory.Strict B] where
  /-- The tensor unit. -/
  unit : B
  /-- The tensor product of objects, 1-cells and 2-cells. -/
  tensor : B × B ⥤ᵖ B
  /-- Interchange is trivial in the specified order. -/
  cubical : Cubical tensor
  /-- The two parenthesizations agree as pseudofunctors. -/
  assoc : tensorLeft tensor = tensorRight tensor
  /-- Left product with the unit is the identity pseudofunctor. -/
  left : (sectR unit B).toPseudofunctor.comp tensor = Pseudofunctor.id B
  /-- Right product with the unit is the identity pseudofunctor. -/
  right : (sectL B unit).toPseudofunctor.comp tensor = Pseudofunctor.id B

/-- An equality of objects identifies their monoidal endomorphism categories. -/
def changeBase {X Y : B} (p : X = Y) : EndMonoidal X ⥤ EndMonoidal Y := by
  subst Y
  exact 𝟭 _

instance {X Y : B} (p : X = Y) : (changeBase p).Monoidal := by
  subst Y
  exact inferInstanceAs (𝟭 (EndMonoidal X)).Monoidal

instance {X Y : B} (p : X = Y) : (changeBase p).IsEquivalence := by
  subst Y
  exact inferInstanceAs (𝟭 (EndMonoidal X)).IsEquivalence

/-- Restrict a pseudofunctor unit law to the endomorphism category. -/
def endUnit {F : B ⥤ᵖ B} (h : F = Pseudofunctor.id B) (X : B) (p : F.obj X = X) :
    onEnd F X ⋙ changeBase p ≅ 𝟭 (EndMonoidal X) := by
  subst F
  exact Iso.refl _

instance endUnit_monoidal {F : B ⥤ᵖ B} (h : F = Pseudofunctor.id B) (X : B)
    (p : F.obj X = X) : (endUnit h X p).hom.IsMonoidal := by
  subst F
  constructor
  · change (𝟙 _ ≫ 𝟙 (𝟙 X)) ≫ 𝟙 _ = 𝟙 _
    simp
  · intro f g
    change (𝟙 _ ≫ 𝟙 (f ≫ g)) ≫ 𝟙 _ = (𝟙 f ⊗ₘ 𝟙 g) ≫ 𝟙 _
    simp

namespace MonoidStructure

variable [Bicategory.Strict B] (G : MonoidStructure B)

/-- Object-level associativity follows by evaluation of pseudofunctors. -/
theorem assoc_obj (X Y Z : B) :
    G.tensor.obj (G.tensor.obj (X,Y),Z) = G.tensor.obj (X,G.tensor.obj (Y,Z)) :=
  congrArg (fun F : (B × B) × B ⥤ᵖ B => F.obj ((X,Y),Z)) G.assoc

/-- Strict left unit on objects. -/
theorem left_obj (X : B) : G.tensor.obj (G.unit,X) = X :=
  congrArg (fun F : B ⥤ᵖ B => F.obj X) G.left

/-- Strict right unit on objects. -/
theorem right_obj (X : B) : G.tensor.obj (X,G.unit) = X :=
  congrArg (fun F : B ⥤ᵖ B => F.obj X) G.right

local notation "M" => EndMonoidal G.unit
local notation "L" => CategoryTheory.Prod.sectL (M) (𝟙_ (M))
local notation "R" => CategoryTheory.Prod.sectR (𝟙_ (M)) (M)
local notation "T" => tensorEnd G.tensor G.unit
local notation "H" => changeBase (G.left_obj G.unit)

/-- The left unit law restricted to endomorphisms. -/
def leftEnd : ((R) ⋙ (T)) ⋙ (H) ≅ 𝟭 (M) := endUnit G.left G.unit (G.left_obj G.unit)

/-- The right unit law restricted to endomorphisms. -/
def rightEnd : ((L) ⋙ (T)) ⋙ (H) ≅ 𝟭 (M) := endUnit G.right G.unit (G.left_obj G.unit)

/-- The section of a bicategory product uses the right unitor at the
identity, while the monoidal product section uses the left unitor. -/
theorem left_μ (f g : M) :
    μ ((R) ⋙ (T)) f g =
      μ (onEnd ((sectR G.unit B).toPseudofunctor.comp G.tensor) G.unit) f g := by
  change _ ≫ (T).map ((MonoidalCategoryStruct.leftUnitor (𝟙_ (M))).hom ×ₘ 𝟙 (f ≫ g)) =
    _ ≫ (T).map ((MonoidalCategoryStruct.rightUnitor (𝟙_ (M))).hom ×ₘ 𝟙 (f ≫ g))
  rw [MonoidalCategory.unitors_equal]
  rfl

instance : G.leftEnd.hom.IsMonoidal where
  unit := (endUnit_monoidal G.left G.unit (G.left_obj G.unit)).unit
  tensor f g := by
    rw [comp_μ, left_μ]
    exact (endUnit_monoidal G.left G.unit (G.left_obj G.unit)).tensor f g

instance : G.rightEnd.hom.IsMonoidal :=
  endUnit_monoidal G.right G.unit (G.left_obj G.unit)

/-- The unit fragment of a Gray monoid. The monoidal equivalence and
its two unit laws are consequences of strict unitality. -/
def unitTensor : UnitTensor B G.unit where
  tensor := G.tensor
  compare := H
  unitors := {
    left := (Functor.associator (R) (T) (H)).symm ≪≫ G.leftEnd
    right := (Functor.associator (L) (T) (H)).symm ≪≫ G.rightEnd
    leftMonoidal := by
      exact inferInstanceAs ((Functor.associator (R) (T) (H)).inv ≫ G.leftEnd.hom).IsMonoidal
    rightMonoidal := by
      exact inferInstanceAs ((Functor.associator (L) (T) (H)).inv ≫ G.rightEnd.hom).IsMonoidal }

/-- Endomorphisms of the unit in a Gray monoid are braided. -/
@[instance_reducible] def braided : BraidedCategory (EndMonoidal G.unit) :=
  G.unitTensor.braided

/-- Tensor two 1-cells by the cubical pseudofunctor. -/
def map {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.tensor.obj (X,Y) ⟶ G.tensor.obj (X',Y') :=
  G.tensor.map (X := (X,Y)) (Y := (X',Y')) (f,g)

/-- Tensoring identity transports gives the transport along the
induced equality of product objects. -/
theorem map_eqToHom {X X' Y Y' : B} (p : X = X') (q : Y = Y') :
    G.map (eqToHom p) (eqToHom q) =
      eqToHom (congrArg G.tensor.obj (Prod.ext p q : (X,Y) = (X',Y'))) := by
  subst X' Y'
  obtain ⟨h, _⟩ := G.cubical.normal (X,Y)
  exact h

/-- The two routes across a rectangle of 1-cells. Only the cubical
order has identity compositor. -/
def interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.map f (𝟙 Y) ≫ G.map (𝟙 X') g ≅ G.map (𝟙 X) g ≫ G.map f (𝟙 Y') :=
  (G.tensor.mapComp (a := (X,Y)) (b := (X',Y)) (c := (X',Y')) (f,𝟙 Y) (𝟙 X',g)).symm ≪≫
    eqToIso (congrArg (fun p : (X,Y) ⟶ (X',Y') => G.tensor.map p)
      (show (f ≫ 𝟙 X', 𝟙 Y ≫ g) = (𝟙 X ≫ f, g ≫ 𝟙 Y') by simp)) ≪≫
    G.tensor.mapComp (a := (X,Y)) (b := (X,Y')) (c := (X',Y')) (𝟙 X,g) (f,𝟙 Y')

/-- The first zigzag, inserting `Y ⊗ X` to the right of `X`. -/
def zig {X Y : B} (ev : G.tensor.obj (X,Y) ⟶ G.unit)
    (coev : G.unit ⟶ G.tensor.obj (Y,X)) : X ⟶ X :=
  eqToHom (G.right_obj X).symm ≫ G.map (𝟙 X) coev ≫ eqToHom (G.assoc_obj X Y X).symm ≫
    G.map ev (𝟙 X) ≫ eqToHom (G.left_obj X)

/-- The second zigzag, inserting `Y ⊗ X` to the left of `Y`. -/
def zag {X Y : B} (ev : G.tensor.obj (X,Y) ⟶ G.unit)
    (coev : G.unit ⟶ G.tensor.obj (Y,X)) : Y ⟶ Y :=
  eqToHom (G.left_obj Y).symm ≫ G.map coev (𝟙 Y) ≫ eqToHom (G.assoc_obj Y X Y) ≫
    G.map (𝟙 Y) ev ≫ eqToHom (G.right_obj Y)

/-- Right duality of objects in the sense of Douglas–Reutter,
Definition 2.1.5. The cusp isomorphisms are 2-cells. Swallowtail
equations for a choice of pivotal structure are separate data. -/
structure DualPair (X Y : B) where
  /-- Evaluation. -/
  ev : G.tensor.obj (X,Y) ⟶ G.unit
  /-- Coevaluation. -/
  coev : G.unit ⟶ G.tensor.obj (Y,X)
  /-- First triangle up to invertible 2-cell. -/
  zigIso : G.zig ev coev ≅ 𝟙 X
  /-- Second triangle up to invertible 2-cell. -/
  zagIso : 𝟙 Y ≅ G.zag ev coev

/-- Existence of left and right object duals without a global choice. -/
structure HasDuals : Prop where
  /-- Every object has a right dual. -/
  right (X : B) : ∃ Y, Nonempty (G.DualPair X Y)
  /-- Every object has a left dual. -/
  left (Y : B) : ∃ X, Nonempty (G.DualPair X Y)

/-- Two-sided tensor inverses are duals. The evaluation and
coevaluation are the identity 1-cells along the inverse laws. -/
def dualOfInverse {X Y : B} (h : G.tensor.obj (X,Y) = G.unit)
    (k : G.tensor.obj (Y,X) = G.unit) : G.DualPair X Y where
  ev := eqToHom h
  coev := eqToHom k.symm
  zigIso := eqToIso (by
    unfold zig
    rw [show 𝟙 X = eqToHom (rfl : X = X) from rfl, map_eqToHom, map_eqToHom]
    simp)
  zagIso := eqToIso (by
    unfold zag
    rw [show 𝟙 Y = eqToHom (rfl : Y = Y) from rfl, map_eqToHom, map_eqToHom]
    simp)

/-- The unit object is its own right dual. -/
def unitDual : G.DualPair G.unit G.unit :=
  G.dualOfInverse (G.left_obj G.unit) (G.right_obj G.unit)

end MonoidStructure
end CatLib.TwoCategory.Gray
