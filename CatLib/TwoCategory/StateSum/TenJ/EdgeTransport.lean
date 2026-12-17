/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:55 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Basic
public import CatLib.TwoCategory.Gray.Algebra.Morphism

/-! # Changing edge representatives on a tetrahedron

For Douglas–Reutter, Lemma 4.1.5, each new edge comes with an
equivalence to the old one. Transport the four triangles and paste
their comparison squares. The internal equivalences on edges 02 and
13 cancel, leaving the same input and output changes for both paths.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Tetra
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

/-- A simultaneous choice of equivalent representatives of the six edges. -/
structure Rebase (q : Tetra G) where
  x01 : B
  x12 : B
  x23 : B
  x02 : B
  x13 : B
  x03 : B
  h01 : Bicategory.Equivalence x01 q.e01
  h12 : Bicategory.Equivalence x12 q.e12
  h23 : Bicategory.Equivalence x23 q.e23
  h02 : Bicategory.Equivalence x02 q.e02
  h13 : Bicategory.Equivalence x13 q.e13
  h03 : Bicategory.Equivalence x03 q.e03

namespace Rebase
variable {q : Tetra G} (d : q.Rebase)

/-- Transport each triangle using the forward maps on its two short
edges and the inverse map on its long edge. -/
def target : Tetra G where
  e01 := d.x01
  e12 := d.x12
  e23 := d.x23
  e02 := d.x02
  e13 := d.x13
  e03 := d.x03
  t012 := G.map d.h01.hom d.h12.hom ≫ q.t012 ≫ d.h02.inv
  t013 := G.map d.h01.hom d.h13.hom ≫ q.t013 ≫ d.h03.inv
  t023 := G.map d.h02.hom d.h23.hom ≫ q.t023 ≫ d.h03.inv
  t123 := G.map d.h12.hom d.h23.hom ≫ q.t123 ≫ d.h13.inv

/-- Simultaneous change of the three consecutive edge labels. -/
abbrev input : d.target.input ⟶ q.input :=
  G.map (G.map d.h01.hom d.h12.hom) d.h23.hom

/-- The comparison square for a transported triangle uses the counit
at its long edge. -/
def triangle {U V W X : B} (i : U ⟶ V) (t : V ⟶ W) (e : Bicategory.Equivalence X W) :
    (i ≫ t ≫ e.inv) ≫ e.hom ≅ i ≫ t :=
  α_ i (t ≫ e.inv) e.hom ≪≫
    (i ◁ᵢ (α_ t e.inv e.hom ≪≫ (t ◁ᵢ e.counit) ≪≫ ρ_ t))

/-- Contracting 012 first cancels the intermediate edge 02. -/
def left : d.target.left ≅ d.input ≫ q.left ≫ d.h03.inv :=
  post (Pasting.slot₁ G (triangle (G.map d.h01.hom d.h12.hom) q.t012 d.h02) d.h23.hom)
    (q.t023 ≫ d.h03.inv)
    (by simp only [Tetra.left, target, Category.assoc])
    (by simp only [Tetra.left, input, Category.assoc])

/-- Contracting 123 first cancels the intermediate edge 13. The
associativity law of the Gray tensor identifies the input changes. -/
def right : d.target.right ≅ d.input ≫ q.right ≫ d.h03.inv :=
  post (G.α d.x01 d.x12 d.x23 ◁ᵢ
      Pasting.slot₂ G d.h01.hom (triangle (G.map d.h12.hom d.h23.hom) q.t123 d.h13))
    (q.t013 ≫ d.h03.inv)
    (by simp only [Tetra.right, target, Category.assoc])
    (by
      simp only [Tetra.right, input, Category.assoc]
      rw [← Category.assoc, G.map_assoc, Category.assoc])

end Rebase
end CatLib.TwoCategory.StateSum.TenJ.Tetra
