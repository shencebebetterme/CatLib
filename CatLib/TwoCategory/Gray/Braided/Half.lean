/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:09:01 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Basic
public import CatLib.TwoCategory.Gray.Algebra.Morphism
public import CatLib.TwoCategory.Morita.Restriction

/-! # Half-braidings and central objects of a Gray monoid

Following Baez and Neuchl, *Higher-Dimensional Algebra I*, §3.1,
pp. 21–22 (https://arxiv.org/abs/q-alg/9511013), a half-braiding on
`X` is a pseudonatural equivalence `X ⊗ - ≃ - ⊗ X` equipped with an
invertible expansion modification and the tetrahedron equation.
We also keep track of strict unit normalization separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

open Crossing
open scoped CategoryTheory.Prod

/-- A pseudonatural family `XY ⟶ YX` with fixed left input. -/
abbrev HalfCrossing (G : MonoidStructure B) (X : B) :=
  Pseudofunctor.StrongTrans (G.tensoringLeft X).toPseudofunctor
    (G.tensoringRight X).toPseudofunctor

namespace Crossing

variable (c : Crossing G) (X : B)

/-- Restrict the crossing in the first variable. The left and right
unitors at an identity agree, so the swapped section has the required
compositor for tensoring on the right. -/
def restrict : HalfCrossing G X where
  app Y := c.atPair X Y
  naturality g := c.slide (𝟙 X) g
  naturality_naturality {Y Z f g} η :=
    c.naturality_naturality (a := (X,Y)) (b := (X,Z)) (f := (𝟙 X,f)) (g := (𝟙 X,g))
      (𝟙 (𝟙 X) ×ₘ η)
  naturality_id Y := by
    let u := Morita.restrictTrans (Bicategory.Prod.sectR X B).toPseudofunctor c
    have w := u.naturality_id Y
    have e : (((Bicategory.Prod.sectR X B).toPseudofunctor.comp
        ((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor)).mapId Y).hom =
        ((G.tensoringRight X).mapId Y).hom := by
      change G.tensor.map₂ (𝟙 _) ≫ G.tensor.map₂ (𝟙 _) ≫ _ = G.tensor.map₂ (𝟙 _) ≫ _
      rw [G.tensor.map₂_id, Category.id_comp]
      rfl
    rw [← e]
    exact w
  naturality_comp {Y Y' Y''} f g := by
    let u := Morita.restrictTrans (Bicategory.Prod.sectR X B).toPseudofunctor c
    have w := u.naturality_comp f g
    have e : (((Bicategory.Prod.sectR X B).toPseudofunctor.comp
        ((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor)).mapComp f g).hom =
        ((G.tensoringRight X).mapComp f g).hom := by
      change G.tensor.map₂ (a := (Y,X)) (b := (Y'',X)) (f := (f ≫ g,𝟙 X))
        (g := (f ≫ g,𝟙 X ≫ 𝟙 X)) (𝟙 (f ≫ g) ×ₘ (ρ_ (𝟙 X)).inv) ≫ G.tensor.map₂ (𝟙 _) ≫ _ =
        G.tensor.map₂ (a := (Y,X)) (b := (Y'',X)) (f := (f ≫ g,𝟙 X))
        (g := (f ≫ g,𝟙 X ≫ 𝟙 X)) (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 X)).inv) ≫ _
      have k : (ρ_ (𝟙 X)).inv = (λ_ (𝟙 X)).inv := by
        rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]
      rw [k, G.tensor.map₂_id]
      exact congrArg (fun t => G.tensor.map₂ (a := (Y,X)) (b := (Y'',X)) (f := (f ≫ g,𝟙 X))
        (g := (f ≫ g,𝟙 X ≫ 𝟙 X)) (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 X)).inv) ≫ t)
        (Category.id_comp _)
    rw [← e]
    exact w

end Crossing

namespace HalfCrossing
variable {X X' Y Y' Z Z' : B} (c : HalfCrossing G X) (d : HalfCrossing G X')

/-- Component of the crossing at the variable object `Y`. -/
abbrev wire (Y : B) : G.obj X Y ⟶ G.obj Y X := c.app Y

/-- Expand a crossing past `YZ` into crossings past the two factors. -/
abbrev expand (Y Z : B) : G.obj X (G.obj Y Z) ⟶ G.obj (G.obj Y Z) X :=
  eqToHom (G.assoc_obj X Y Z).symm ≫ G.R (c.wire Y) Z ≫
    G.α Y X Z ≫ G.L Y (c.wire Z) ≫ eqToHom (G.assoc_obj Y Z X).symm

/-- A family of mixed squares for `f : X ⟶ X'` and all `g : Y ⟶ Y'`.
When `f` is identity this is the type of the pseudonaturality squares. -/
abbrev Squares (f : X ⟶ X') :=
  ∀ {Y Y' : B} (g : Y ⟶ Y'), G.map f g ≫ d.wire Y' ≅ c.wire Y ≫ G.map g f

variable {c d} {f : X ⟶ X'} (s : c.Squares d f)

/-- Apply a mixed crossing square in the first two slots. -/
def right (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map (G.map f g) h ≫ G.R (d.wire Y') Z' ≅
      G.R (c.wire Y) Z ≫ G.map (G.map g f) h :=
  (G.tensor.mapComp (a := (G.obj X Y,Z)) (b := (G.obj X' Y',Z')) (c := (G.obj Y' X',Z'))
    (G.map f g,h) (d.wire Y',𝟙 Z')).symm ≪≫
    G.tensor.map₂Iso ((s g).prod ((ρ_ h) ≪≫ (λ_ h).symm)) ≪≫
    G.tensor.mapComp (a := (G.obj X Y,Z)) (b := (G.obj Y X,Z)) (c := (G.obj Y' X',Z'))
      (c.wire Y,𝟙 Z) (G.map g f,h)

/-- Apply a mixed crossing square in the last two slots. -/
def left (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map g (G.map f h) ≫ G.L Y' (d.wire Z') ≅
      G.L Y (c.wire Z) ≫ G.map g (G.map h f) :=
  (G.tensor.mapComp (a := (Y,G.obj X Z)) (b := (Y',G.obj X' Z')) (c := (Y',G.obj Z' X'))
    (g,G.map f h) (𝟙 Y',d.wire Z')).symm ≪≫
    G.tensor.map₂Iso (((ρ_ g) ≪≫ (λ_ g).symm).prod (s h)) ≪≫
    G.tensor.mapComp (a := (Y,G.obj X Z)) (b := (Y,G.obj Z X)) (c := (Y',G.obj Z' X'))
      (𝟙 Y,c.wire Z) (g,G.map h f)

set_option maxHeartbeats 800000 in
/-- Paste the two mixed squares to move through the expanded crossing. -/
def square (g : Y ⟶ Y') (h : Z ⟶ Z') :
    G.map f (G.map g h) ≫ d.expand Y' Z' ≅
      c.expand Y Z ≫ G.map (G.map g h) f := by
  let q : G.map (G.map g f) h ≫ G.α Y' X' Z' ≫ G.L Y' (d.wire Z') ≅
      (G.α Y X Z ≫ G.L Y (c.wire Z)) ≫ G.map g (G.map h f) :=
    rebase (left (c := c) (d := d) (f := f) s g h)
      (G.assoc_obj Y X Z).symm rfl (by align_wires) (by align_wires)
  exact rebase (paste (right (c := c) (d := d) (f := f) s g h) q)
    (G.assoc_obj X Y Z) (G.assoc_obj Y' Z' X').symm
    (by unfold expand; align_wires) (by unfold expand; align_wires)

/-- The invertible comparison from the single to the expanded crossing. -/
abbrev Expansion (c : HalfCrossing G X) :=
  ∀ Y Z : B, c.wire (G.obj Y Z) ≅ c.expand Y Z

/-- Naturality of expansion in the two tensor inputs and across `f`. -/
def Compatible (r : c.Expansion) (t : d.Expansion) : Prop :=
  ∀ {Y Y' Z Z' : B} (g : Y ⟶ Y') (h : Z ⟶ Z'),
    whiskerLeftIso (G.map f (G.map g h)) (t Y' Z') ≪≫ square (c := c) (d := d) (f := f) s g h =
      s (G.map g h) ≪≫ whiskerRightIso (r Y Z) (G.map (G.map g h) f)

end HalfCrossing

namespace HalfCrossing

open Crossing.Hexagons
variable {X : B} {c : HalfCrossing G X} (r : c.Expansion) (Y Z W : B)

scoped macro "half_rebracket " i:term:max : term =>
  `(rebase $i (by align_wires) (by align_wires)
    (by (try simp only [expand, MonoidStructure.α, MonoidStructure.L_comp,
      MonoidStructure.R_comp, MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc,
      eqToHom_trans]); align_wires)
    (by (try simp only [expand, MonoidStructure.α, MonoidStructure.L_comp,
      MonoidStructure.R_comp, MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc,
      eqToHom_trans]); align_wires))

theorem app_heq {Y Z : B} (p : Y = Z) : HEq (c.wire Y) (c.wire Z) := by subst Z; rfl

set_option maxHeartbeats 1200000

/-- Move `X` through each of `Y,Z,W` successively. -/
abbrev path (c : HalfCrossing G X) (Y Z W : B) :=
  eqToHom (G.assoc_obj X (G.obj Y Z) W).symm ≫ G.R (c.expand Y Z) W ≫
    G.α (G.obj Y Z) X W ≫ G.L (G.obj Y Z) (c.wire W) ≫
    eqToHom (G.assoc_obj (G.obj Y Z) W X).symm

/-- Decompose the crossing by splitting off `W` first. -/
def splitLast : c.wire (G.obj (G.obj Y Z) W) ≅ c.path Y Z W := by
  unfold path
  exact r (G.obj Y Z) W ≪≫ half_rebracket
    (whiskerRightIso (onR (G := G) (r Y Z) W)
      (G.α (G.obj Y Z) X W ≫ G.L (G.obj Y Z) (c.wire W)))

/-- Decompose the crossing by splitting off `Y` first. -/
def splitFirst : c.wire (G.obj (G.obj Y Z) W) ≅ c.path Y Z W := by
  let p := (r Y (G.obj Z W) ≪≫
    half_rebracket (whiskerLeftIso (G.R (c.wire Y) (G.obj Z W) ≫ G.α Y X (G.obj Z W))
      (onL (G := G) Y (r Z W))) :
      c.wire (G.obj Y (G.obj Z W)) ≅
        eqToHom (G.assoc_obj X Y (G.obj Z W)).symm ≫ G.R (c.wire Y) (G.obj Z W) ≫
          G.α Y X (G.obj Z W) ≫ G.L Y (c.expand Z W) ≫ eqToHom (G.assoc_obj Y (G.obj Z W) X).symm)
  exact rebase p (by align_wires) (by align_wires) (app_heq (G.assoc_obj Y Z W).symm)
    (by unfold path expand; simp only [MonoidStructure.α, MonoidStructure.L_comp,
      MonoidStructure.R_comp, MonoidStructure.L_eq, MonoidStructure.R_eq, Category.assoc,
      eqToHom_trans]; align_wires)

end HalfCrossing

/-- A half-braiding with the equivalences and the tetrahedron of §3.1. -/
structure HalfBraiding (G : MonoidStructure B) (X : B) where
  /-- The pseudonatural crossing `XY ⟶ YX`. -/
  crossing : HalfCrossing G X
  /-- Adjoint equivalences on objects. -/
  component (Y : B) : Bicategory.Equivalence (G.obj X Y) (G.obj Y X)
  /-- Their underlying arrows are exactly the crossing components. -/
  component_hom (Y : B) : (component Y).hom = crossing.app Y
  /-- Expand the crossing through a product. -/
  expand : crossing.Expansion
  /-- The expansion is a modification. -/
  natural : HalfCrossing.Compatible (c := crossing) (d := crossing) (f := 𝟙 X)
    (fun g => crossing.naturality g) expand expand
  /-- Decomposition on three tensor factors is independent of bracketing. -/
  tetrahedron (Y Z W : B) :
    HalfCrossing.splitLast (c := crossing) expand Y Z W =
    HalfCrossing.splitFirst (c := crossing) expand Y Z W

/-- An object of the center with its chosen half-braiding. -/
structure CenterObject (G : MonoidStructure B) where
  /-- Underlying object. -/
  obj : B
  /-- The half-braiding at this object. -/
  half : HalfBraiding G obj

/-- Strict unit normalization at the object and both expansion cells. -/
structure HalfBraiding.UnitNormalized {X : B} (c : HalfBraiding G X) : Prop where
  unit : c.crossing.app G.unit = eqToHom ((G.right_obj X).trans (G.left_obj X).symm)
  left (Y : B) : IsIdentity (c.expand G.unit Y)
  right (Y : B) : IsIdentity (c.expand Y G.unit)

namespace Braiding
variable (b : Braiding G)

/-- Fixing the first input gives a half-braiding. Its tetrahedron is the
right four-object braiding axiom and its expansion is the original hexagon. -/
def half (X : B) : HalfBraiding G X where
  crossing := b.braid.restrict X
  component := b.component X
  component_hom _ := rfl
  expand := b.hex.R X
  natural := fun _ _ => b.hex.naturalR (𝟙 X) _ _
  tetrahedron Y Z W := b.coherent.right X Y Z W

/-- Every object in a braided Gray monoid gives a central object. -/
def central (X : B) : CenterObject G := ⟨X,b.half X⟩

theorem half_normalized (u : b.UnitNormalized) (X : B) : (b.half X).UnitNormalized :=
  ⟨u.right X, u.R₂ X, u.R₃ X⟩

end Braiding

namespace Crossing
variable {X X' X'' Y Y' Y'' : B}

/-- The square obtained by moving across two successive pairs of inputs.
The boundary is expressed using both original tensor compositors. -/
def along (f : X ⟶ X') (g : Y ⟶ Y') (h : X' ⟶ X'') (k : Y' ⟶ Y'')
    {a : G.obj X Y ⟶ G.obj Y X} {b : G.obj X' Y' ⟶ G.obj Y' X'}
    {d : G.obj X'' Y'' ⟶ G.obj Y'' X''}
    (u : G.map f g ≫ b ≅ a ≫ G.map g f) (v : G.map h k ≫ d ≅ b ≫ G.map k h) :
    G.map (f ≫ h) (g ≫ k) ≫ d ≅ a ≫ G.map (g ≫ k) (f ≫ h) :=
  whiskerRightIso (G.tensor.mapComp (a := (X,Y)) (b := (X',Y')) (c := (X'',Y''))
    (f,g) (h,k)) d ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (G.map f g) v ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso u (G.map k h) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso a (((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor).mapComp
      (a := (X,Y)) (b := (X',Y')) (c := (X'',Y'')) (f,g) (h,k)).symm

theorem slide_comp (c : Crossing G) (f : X ⟶ X') (g : Y ⟶ Y') (h : X' ⟶ X'') (k : Y' ⟶ Y'') :
    c.slide (f ≫ h) (g ≫ k) =
      along (G := G) f g h k (c.slide f g) (c.slide h k) := by
  have e := c.naturality_comp (a := (X,Y)) (b := (X',Y')) (c := (X'',Y'')) (f,g) (h,k)
  apply Iso.ext
  let t := ((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor).mapComp
      (a := (X,Y)) (b := (X',Y')) (c := (X'',Y'')) (f,g) (h,k)
  rw [← cancel_mono (c.atPair X Y ◁ t.hom)]
  dsimp only [along, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Category.assoc, t]
  erw [whiskerLeft_inv_hom, Category.comp_id]
  exact e

end Crossing

namespace CenterObject
variable (C D : CenterObject G)

/-- The comparison for a central arrow is a mixed square, with the
two factorizations spelling out its modification naturality. The
component in the usual definition is the square at `𝟙 Y`. -/
structure Hom where
  /-- Underlying 1-cell. -/
  hom : C.obj ⟶ D.obj
  /-- Slide `hom` and `g` past the two half-braidings simultaneously. -/
  slide : C.half.crossing.Squares D.half.crossing hom
  /-- First move the variable input, then the central arrow. -/
  second {Y Z : B} (g : Y ⟶ Z) :
    HEq (slide g) (Crossing.along (G := G) (𝟙 C.obj) g hom (𝟙 Z)
      (C.half.crossing.naturality g) (slide (𝟙 Z)))
  /-- First move the central arrow, then the variable input. -/
  first {Y Z : B} (g : Y ⟶ Z) :
    HEq (slide g) (Crossing.along (G := G) hom (𝟙 Y) (𝟙 D.obj) g
      (slide (𝟙 Y)) (D.half.crossing.naturality g))
  /-- Compatibility with 2-cells in the variable input. -/
  natural {Y Z : B} {g k : Y ⟶ Z} (η : g ⟶ k) :
    G.tensor.map₂ (a := (C.obj,Y)) (b := (D.obj,Z)) (f := (hom,g)) (g := (hom,k))
      (𝟙 hom ×ₘ η) ▷ D.half.crossing.app Z ≫ (slide k).hom =
    (slide g).hom ≫ C.half.crossing.app Y ◁
      G.tensor.map₂ (a := (Y,C.obj)) (b := (Z,D.obj)) (f := (g,hom)) (g := (k,hom))
        (η ×ₘ 𝟙 hom)
  /-- A central arrow intertwines the two expansion modifications. -/
  expansion : HalfCrossing.Compatible (c := C.half.crossing) (d := D.half.crossing) (f := hom)
    slide C.half.expand D.half.expand

variable {C D}

/-- The component of a central arrow at an object. -/
def Hom.app (F : C.Hom D) (Y : B) :
    G.R F.hom Y ≫ D.half.crossing.app Y ≅ C.half.crossing.app Y ≫ G.L Y F.hom :=
  F.slide (𝟙 Y)

/-- A central 2-cell commutes with the crossing squares. -/
@[ext] structure Change (F H : C.Hom D) where
  /-- The underlying 2-cell. -/
  cell : F.hom ⟶ H.hom
  /-- The modification equation on every mixed crossing square. -/
  natural {Y Z : B} (g : Y ⟶ Z) :
    G.tensor.map₂ (a := (C.obj,Y)) (b := (D.obj,Z)) (f := (F.hom,g)) (g := (H.hom,g))
      (cell ×ₘ 𝟙 g) ▷ D.half.crossing.app Z ≫ (H.slide g).hom =
    (F.slide g).hom ≫ C.half.crossing.app Y ◁
      G.tensor.map₂ (a := (Y,C.obj)) (b := (Z,D.obj)) (f := (g,F.hom)) (g := (g,H.hom))
        (𝟙 g ×ₘ cell)

end CenterObject

namespace Braiding
variable (b : Braiding G) {X X' : B}

/-- Every 1-cell in the ambient braided 2-category lifts using the
braiding's pseudonaturality in both inputs. -/
def centralHom (f : X ⟶ X') : (b.central X).Hom (b.central X') where
  hom := f
  slide g := b.braid.slide f g
  first {Y Z} g := by
    change HEq (b.braid.slide f g)
      (Crossing.along (G := G) f (𝟙 Y) (𝟙 X') g (b.braid.slide f (𝟙 Y)) (b.braid.slide (𝟙 X') g))
    rw [← Crossing.slide_comp, Category.comp_id, Category.id_comp]
  second {Y Z} g := by
    change HEq (b.braid.slide f g)
      (Crossing.along (G := G) (𝟙 X) g f (𝟙 Z) (b.braid.slide (𝟙 X) g) (b.braid.slide f (𝟙 Z)))
    rw [← Crossing.slide_comp, Category.comp_id, Category.id_comp]
  natural {Y Z g k} η := b.braid.naturality_naturality
    (a := (X,Y)) (b := (X',Z)) (f := (f,g)) (g := (f,k)) (𝟙 f ×ₘ η)
  expansion := fun _ _ => b.hex.naturalR f _ _

/-- A 2-cell in the ambient category lifts without changing its underlying arrow. -/
def centralChange {f h : X ⟶ X'} (η : f ⟶ h) :
    CenterObject.Change (b.centralHom f) (b.centralHom h) where
  cell := η
  natural {Y Z} g := b.braid.naturality_naturality
    (a := (X,Y)) (b := (X',Z)) (f := (f,g)) (g := (h,g)) (η ×ₘ 𝟙 g)

end Braiding

namespace CenterObject
variable {C D : CenterObject G}

/-- The identity central 2-cell. -/
def Change.id (F : C.Hom D) : Change F F where
  cell := 𝟙 F.hom
  natural {Y Z} g := by
    change G.cell (𝟙 F.hom) (𝟙 g) ▷ _ ≫ _ = _ ≫ _ ◁ G.cell (𝟙 g) (𝟙 F.hom)
    rw [G.cell_id, G.cell_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- Composition of compatible 2-cells is composition on the underlying cells. -/
def Change.comp {F H K : C.Hom D} (p : Change F H) (q : Change H K) : Change F K where
  cell := p.cell ≫ q.cell
  natural {Y Z} g := by
    have l := G.cell_comp p.cell q.cell (𝟙 g) (𝟙 g)
    have r := G.cell_comp (𝟙 g) (𝟙 g) p.cell q.cell
    rw [Category.id_comp] at l r
    change G.cell (p.cell ≫ q.cell) (𝟙 g) ▷ _ ≫ _ = _ ≫ _ ◁ G.cell (𝟙 g) (p.cell ≫ q.cell)
    rw [l, r, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    erw [q.natural g, ← Category.assoc, p.natural g, Category.assoc]
    rfl

/-- The hom category in the center, with its faithful forgetful functor. -/
instance homCategory : Category (C.Hom D) where
  Hom := Change
  id := Change.id
  comp := Change.comp
  id_comp p := Change.ext (Category.id_comp p.cell)
  comp_id p := Change.ext (Category.comp_id p.cell)
  assoc p q r := Change.ext (Category.assoc p.cell q.cell r.cell)

/-- Forget a central comparison on a 1-cell, or compatibility on a 2-cell. -/
def forget (C D : CenterObject G) : C.Hom D ⥤ (C.obj ⟶ D.obj) where
  obj F := F.hom
  map η := η.cell

instance : (forget C D).Faithful where
  map_injective h := Change.ext h

end CenterObject

namespace Braiding
variable (b : Braiding G) (X Y : B)

/-- On each hom category the central lift acts by the actual underlying
1-cells and 2-cells. -/
def centralFunctor : (X ⟶ Y) ⥤ (b.central X).Hom (b.central Y) where
  obj f := b.centralHom f
  map η := b.centralChange η
  map_id _ := CenterObject.Change.ext rfl
  map_comp _ _ := CenterObject.Change.ext rfl

/-- The lift of the braiding is locally fully faithful. -/
def centralFullyFaithful : (b.centralFunctor X Y).FullyFaithful where
  preimage η := η.cell
  map_preimage _ := CenterObject.Change.ext rfl
  preimage_map _ := rfl

/-- On hom categories, forgetting after the lift is the identity. -/
theorem central_forget :
    b.centralFunctor X Y ⋙ CenterObject.forget (b.central X) (b.central Y) = 𝟭 (X ⟶ Y) := rfl

end Braiding

end CatLib.TwoCategory.Gray
