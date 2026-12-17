/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:15:17 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Bimodule
public import CatLib.TwoCategory.Local.Gray.Module
public import CatLib.TwoCategory.Condensation.Separable
public import CatLib.TwoCategory.Gray.Braided.Coherence

/-! # Rigid and separable algebras in a Gray monoid

Décoppet, *Rigid and Separable Algebras in Fusion 2-Categories*,
Definitions 2.1.1 and 2.1.7 (https://arxiv.org/abs/2205.06453).
The tensor square carries the outer actions. We specify their
constraints and the multiplication comparisons directly from the
algebra structure. The coherence equations for these fixed cells are
separate propositions, automatically proved below in locally thin homs.
A bimodule adjunction requires equivariance of both unit and counit,
and separability requires a bimodule section of the counit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
variable {A : B} (S : Algebra G A)

namespace Outer
open Crossing Crossing.Hexagons
set_option maxHeartbeats 1500000

/-- Act on the first factor of the tensor square. -/
abbrev l : G.obj A (G.obj A A) ⟶ G.obj A A :=
  eqToHom (G.assoc_obj A A A).symm ≫ G.R S.mul A

/-- Act on the second factor of the tensor square. -/
abbrev r : G.obj (G.obj A A) A ⟶ G.obj A A :=
  G.α A A A ≫ G.L A S.mul

/-- Rebracket the four input wires of the outer actions. -/
local macro "outer_cell " i:term:max : term =>
  `(rebase $i (by align_wires) (by align_wires)
    (by (try simp only [l, r, Pasting.first, Pasting.last, Pasting.insertL, Pasting.insertR,
      RightPasting.first, RightPasting.last, Mixed.last, MonoidStructure.α,
      MonoidStructure.L_comp, MonoidStructure.R_comp, MonoidStructure.L_eq,
      MonoidStructure.R_eq, Category.assoc]); align_wires)
    (by (try simp only [l, r, Pasting.first, Pasting.last, Pasting.insertL, Pasting.insertR,
      RightPasting.first, RightPasting.last, Mixed.last, MonoidStructure.α,
      MonoidStructure.L_comp, MonoidStructure.R_comp, MonoidStructure.L_eq,
      MonoidStructure.R_eq, Category.assoc]); align_wires))

/-- Associator on the left is the algebra associator tensored on the right. -/
def assocL : Pasting.Assoc G S.mul (l S) := outer_cell (onR (G := G) S.assoc A)

/-- Associator on the right is the algebra associator tensored on the left. -/
def assocR : RightPasting.Assoc G S.mul (r S) := outer_cell (onL (G := G) A S.assoc)

/-- Left unitor on the first factor. -/
def unitL : Pasting.Left G S.one (l S) :=
  outer_cell (onR (G := G) S.left A ≪≫ eqToIso (G.map_id_id A A))

/-- Right unitor on the second factor. -/
def unitR : RightPasting.Right G S.one (r S) :=
  outer_cell (onL (G := G) A S.right ≪≫ eqToIso (G.map_id_id A A))

/-- The mixed comparison is exactly the Gray interchange of the products. -/
def crossing : Mixed.Assoc G (l S) (r S) (r S) (l S) :=
  outer_cell (G.interchanger S.mul S.mul)

/-- Left comparison for the multiplication map. -/
def compareL : l S ≫ S.mul ≅ G.L A S.mul ≫ S.mul := outer_cell S.assoc

/-- Right comparison for the multiplication map. -/
def compareR : r S ≫ S.mul ≅ G.R S.mul A ≫ S.mul := S.assoc.symm

/-- Proof obligations for the prescribed outer actions. All structural
1- and 2-cells have already been fixed by `S`. -/
structure Coherent : Prop where
  leftPentagon : Pasting.pentagonLong G S.mul (l S) S.assoc (assocL S) =
    Pasting.pentagonShort G S.mul (l S) (assocL S)
  leftTriangle : Pasting.triangleRight G S.mul S.one (l S) S.right =
    Pasting.triangleLeft G S.mul S.one (l S) (assocL S) (unitL S)
  rightPentagon : RightPasting.pentagonLong G S.mul (r S) S.assoc (assocR S) =
    RightPasting.pentagonShort G S.mul (r S) (assocR S)
  rightTriangle : RightPasting.triangleRight G S.one (r S) (unitR S) =
    RightPasting.triangleLeft G S.mul S.one (r S) (assocR S) S.left
  mixedL : Mixed.Pentagon G S.mul (l S) (r S) (l S) (l S) (r S) (l S) (r S) (l S) (l S)
    (assocL S) (crossing S) (crossing S) (crossing S) (assocL S)
  mixedR : Mixed.Pentagon G (l S) (r S) S.mul (r S) (l S) (r S) (r S) (r S) (r S) (l S)
    (crossing S) (crossing S) (assocR S) (assocR S) (crossing S)

/-- The tensor square with the two outer actions. -/
def square (d : Coherent S) : S.Bimodule S (G.obj A A) where
  left := ⟨l S, assocL S, unitL S, d.leftPentagon, d.leftTriangle⟩
  right := ⟨r S, assocR S, unitR S, d.rightPentagon, d.rightTriangle⟩
  mixed := crossing S
  leftPentagon := d.mixedL
  rightPentagon := d.mixedR

/-- Proof obligations for the fixed action comparisons on multiplication. -/
structure Multiplicative (d : Coherent S) : Prop where
  leftAssoc : Pasting.sourceAssoc G (assocL S) (compareL S) =
    Pasting.targetAssoc G S.id.mul (compareL S) S.assoc
  leftUnit : Pasting.sourceUnit (unitL S) S.mul =
    Pasting.targetLeft G S.id.one (compareL S) S.left
  rightAssoc : RightPasting.sourceAssoc (S := S) (compareR S) (assocR S) =
    RightPasting.targetAssoc (S := S) (compareR S) S.assoc
  rightUnit : Pasting.sourceUnit (unitR S) S.mul =
    RightPasting.targetUnit (S := S) (compareR S) S.right
  mixed : Bimodule.source (square S d) S.regularBimodule (compareL S) (compareR S) =
    Bimodule.target (square S d) S.regularBimodule (compareL S) (compareR S)

/-- The product as a bimodule map with the prescribed associators. -/
def multiplication (d : Coherent S) (m : Multiplicative S d) :
    (square S d).Map S.regularBimodule where
  right := ⟨S.mul, compareR S, m.rightAssoc, m.rightUnit⟩
  act := compareL S
  assoc := m.leftAssoc
  unit := m.leftUnit
  compat := m.mixed

variable [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]

theorem coherentOfThin : Coherent S := by
  constructor <;> exact Iso.ext (Subsingleton.elim _ _)

theorem multiplicativeOfThin (d : Coherent S) : Multiplicative S d := by
  constructor <;> exact Iso.ext (Subsingleton.elim _ _)

end Outer
namespace Bimodule

variable {A D X Y Z : B} {S : Algebra G A} {T : Algebra G D}
    {M : S.Bimodule T X} {N : S.Bimodule T Y} {P : S.Bimodule T Z}

/-- The two comparison squares of a fixed underlying 1-cell, oriented
from the target actions to the source actions. -/
structure Comparisons (M : S.Bimodule T X) (N : S.Bimodule T Y) (f : X ⟶ Y) where
  /-- The left action comparison. -/
  left : G.L A f ≫ N.left.act ≅ M.left.act ≫ f
  /-- The right action comparison. -/
  right : G.R f D ≫ N.right.act ≅ M.right.act ≫ f

/-- Read off both comparisons from an actual bimodule map. -/
def Map.comparisons (F : M.Map N) : Comparisons M N F.right.hom :=
  ⟨F.act.symm, F.right.act.symm⟩

/-- Stack the two left comparisons and the two right comparisons.
This gives the cells against which equivariance of the unit and counit
of a bimodule adjunction is tested. -/
def compose (F : M.Map N) (H : N.Map P) : Comparisons M P (F.right.hom ≫ H.right.hom) where
  left := Square.chain (G.tensoringLeft A).toPseudofunctor F.act.symm H.act.symm
  right := Square.chain (G.tensoringRight D).toPseudofunctor F.right.act.symm H.right.act.symm

/-- Equivariance on both sides of a 2-cell. -/
structure Equivariant {f g : X ⟶ Y} (a : Comparisons M N f) (b : Comparisons M N g)
    (u : f ⟶ g) : Prop where
  left : (G.tensoringLeft A).map₂ u ▷ N.left.act ≫ b.left.hom = a.left.hom ≫ M.left.act ◁ u
  right : (G.tensoringRight D).map₂ u ▷ N.right.act ≫ b.right.hom = a.right.hom ≫ M.right.act ◁ u

/-- An adjunction of bimodule maps. Both triangle equations are inherited
from the ambient adjunction. Both maps of the adjunction must intertwine
the left and right action squares. -/
structure Adjunction (F : M.Map N) (H : N.Map M) where
  /-- Underlying adjunction. -/
  base : Bicategory.Adjunction F.right.hom H.right.hom
  /-- Unit in the bimodule hom category. -/
  unit : Equivariant M.id.comparisons (compose F H) base.unit
  /-- Counit in the bimodule hom category. -/
  counit : Equivariant (compose H F) N.id.comparisons base.counit

/-- A bimodule section of the counit of an adjunction. -/
structure Section {F : M.Map N} {H : N.Map M} (d : Adjunction F H) where
  /-- The section is a 2-cell in the ambient hom category. -/
  cell : 𝟙 Y ⟶ H.right.hom ≫ F.right.hom
  /-- It is a bimodule transformation. -/
  equivariant : Equivariant N.id.comparisons (compose H F) cell
  /-- Its composite with the counit is the identity. -/
  split : cell ≫ d.base.counit = 𝟙 (𝟙 Y)

/-- The underlying right-module object. -/
abbrev underlying (M : S.Bimodule T X) : T.Module := ⟨X, M.right⟩

/-- Forget the left action. The two right-equivariance equations
make the unit and counit actual right module 2-cells. -/
def Adjunction.right {F : M.Map N} {H : N.Map M} (d : Adjunction F H) :
    Bicategory.Adjunction (show M.underlying ⟶ N.underlying from F.right)
      (show N.underlying ⟶ M.underlying from H.right) where
  unit := RightModule.Cell.ofRev (F := M.right.id) (H := F.right.comp H.right)
    d.base.unit (by rw [RightModule.comp_square]; exact d.unit.right)
  counit := RightModule.Cell.ofRev (F := H.right.comp F.right) (H := N.right.id)
    d.base.counit (by rw [RightModule.comp_square]; exact d.counit.right)
  left_triangle := RightModule.Cell.ext d.base.left_triangle
  right_triangle := RightModule.Cell.ext d.base.right_triangle

/-- The bimodule section splits the right-module counit. -/
def Section.right {F : M.Map N} {H : N.Map M} {d : Adjunction F H} (s : Section d) :
    SeparableAdjunction (show M.underlying ⟶ N.underlying from F.right)
      (show N.underlying ⟶ M.underlying from H.right) where
  toAdjunction := d.right
  section_ := RightModule.Cell.ofRev (F := N.right.id) (H := H.right.comp F.right)
    s.cell (by rw [RightModule.comp_square]; exact s.equivariant.right)
  section_counit := RightModule.Cell.ext s.split

end Bimodule

/-- Rigid algebra data, including the canonical outer tensor-square
coherence and a right adjoint of multiplication as a bimodule map. -/
structure Rigid where
  /-- Coherence proofs for the fixed outer actions. -/
  coherent : Outer.Coherent S
  /-- Coherence proofs for the fixed multiplication comparisons. -/
  multiplicative : Outer.Multiplicative S coherent
  /-- The right adjoint with both module comparisons. -/
  dual : S.regularBimodule.Map (Outer.square S coherent)
  /-- Its bimodule adjunction with multiplication. -/
  adj : Bimodule.Adjunction (Outer.multiplication S coherent multiplicative) dual

/-- A rigid algebra equipped with an equivariant section of the counit. -/
structure Separable extends S.Rigid where
  /-- The section in the bimodule sense. -/
  sectionOf : Bimodule.Section adj

/-- The counit of a separable algebra is split in the underlying hom category. -/
def Separable.splitEpi {S : Algebra G A} (s : S.Separable) : SplitEpi s.adj.base.counit :=
  ⟨s.sectionOf.cell, s.sectionOf.split⟩

/-- The regular right module of a separable algebra is a condensation
of the tensor square in the strict 2-category of right modules. -/
def Separable.toCondensation {S : Algebra G A} (s : S.Separable) :
    Condensation (Outer.square S s.coherent).underlying S.regularBimodule.underlying :=
  s.sectionOf.right.toCondensation

/-- An action comparison transfers to the inverse of an equivalence by
inserting the inverse counit and removing the inverse unit. -/
def inverseComparison (P : B ⥤ᵖ B) {X Y : B} {x : P.obj X ⟶ X} {y : P.obj Y ⟶ Y}
    {f : X ⟶ Y} {g : Y ⟶ X} (a : x ≫ f ≅ P.map f ≫ y)
    (i : 𝟙 X ≅ f ≫ g) (e : g ≫ f ≅ 𝟙 Y) :
    y ≫ g ≅ P.map g ≫ x :=
  (λ_ _).symm ≪≫
    whiskerRightIso ((P.mapId Y).symm ≪≫ P.map₂Iso e.symm ≪≫ P.mapComp g f) (y ≫ g) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (P.map g)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso a.symm g ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso x i.symm ≪≫ ρ_ _)

section LocallyThin
variable [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]

/-- The inverse of multiplication has a canonical bimodule structure
whenever multiplication is an equivalence and the homs are thin. -/
def dualOfEquivalence {g : A ⟶ G.obj A A} (i : 𝟙 (G.obj A A) ≅ S.mul ≫ g)
    (e : g ≫ S.mul ≅ 𝟙 A) : S.regularBimodule.Map (Outer.square S (Outer.coherentOfThin S)) where
  right := {
    hom := g
    act := inverseComparison (G.tensoringRight A).toPseudofunctor (Outer.compareR S) i e
    assoc := Iso.ext (Subsingleton.elim _ _)
    unit := Iso.ext (Subsingleton.elim _ _) }
  act := inverseComparison (G.tensoringLeft A).toPseudofunctor (Outer.compareL S) i e
  assoc := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)
  compat := Iso.ext (Subsingleton.elim _ _)

/-- For locally thin Gray monoids, an equivalence as multiplication
suffices for separability. No thinness of the 1-cells is needed. -/
def separableOfEquivalence {g : A ⟶ G.obj A A} (i : 𝟙 (G.obj A A) ≅ S.mul ≫ g)
    (e : g ≫ S.mul ≅ 𝟙 A) : S.Separable where
  coherent := Outer.coherentOfThin S
  multiplicative := Outer.multiplicativeOfThin S _
  dual := dualOfEquivalence S i e
  adj := {
    base := {
      unit := i.hom
      counit := e.hom
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }
    unit := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    counit := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ }
  sectionOf := {
    cell := e.inv
    equivariant := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    split := e.inv_hom_id }

/-- The unit algebra is separable in every locally thin Gray monoid. -/
def unitSeparable (G : MonoidStructure B) : (unit G).Separable :=
  separableOfEquivalence (unit G) (g := eqToHom (G.left_obj G.unit).symm)
    (eqToIso (by simp [unit])) (eqToIso (by simp [unit]))

end LocallyThin

section Thin
variable [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]

/-- All algebras in a Gray monoid thin in both dimensions are separable.
The section is the inverse of the algebra right unitor. -/
def separableOfThin : S.Separable :=
  separableOfEquivalence S (g := Pasting.insertR G S.one A)
    (eqToIso (Subsingleton.elim _ _)) S.right

end Thin

end Algebra
end CatLib.TwoCategory.Gray
