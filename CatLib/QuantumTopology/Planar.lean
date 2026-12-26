/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:37:57 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Composition
public import CatLib.CategoryTheory.Bicategory.Biadjunction.Pivotal
import CatLib.TwoCategory.StateSum.Dimension.FactorisationWeight

/-! # Planar pivots and the two closures of a strand

Transporting the second adjunction along the double-dual identity gives
a CatLib ambidextrous adjunction. The mate axiom then gives rotation,
including the transports on the ends of the coupon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {X Y Z : B}

/-- The ambidextrous adjunction attached to a biadjoint pair. -/
def Ambi.ofBiadjunction {f : X ⟶ Y} {g : Y ⟶ X} (d : Biadjunction f g) : Ambi f :=
  ⟨g, d.rightAdj, d.leftAdj⟩

namespace Planar
variable (P : Bicategory.PlanarPivotal B) {f g : X ⟶ Y}

/-- The planar data supply both adjunctions on the actual chosen dual. -/
def ofStrict : Planar B where
  dual f := Ambi.ofBiadjunction (P.biadjunction f)
  rotation {_ _ f g} u :=
    (P.isPivotal_biadjunction f).rotate_eq (P.isPivotal_biadjunction g) u

/-- Both adjunctions agree on the nose after transport to the chosen dual. -/
theorem dual_eq_of_isPivotal {r : Y ⟶ X} {d : Biadjunction f r} (hd : d.IsPivotal P) :
    (ofStrict P).dual f = Ambi.ofBiadjunction d := by
  obtain ⟨e, _, ho, hb⟩ := hd
  subst r
  change (P.adj f) = d.rightAdj at ho
  change (P.adj (P.dual f)).ofEqRight (P.dual_dual f) = d.leftAdj at hb
  simp only [ofStrict, Ambi.ofBiadjunction, PlanarPivotal.biadjunction, ho, hb]

private theorem id_adj (X : B) :
    (P.adj (𝟙 X)).ofEqRight (P.dual_id X) = Bicategory.Adjunction.id X := by
  ext
  · exact (PlanarPivotal.unit_ofEqRight _ _).trans (P.unit_id X)
  · exact (PlanarPivotal.counit_ofEqRight _ _).trans (P.counit_id X)

theorem ofStrict_flip (f : X ⟶ Y) :
    (ofStrict P).dual ((ofStrict P).dual f).star = ((ofStrict P).dual f).flip :=
  dual_eq_of_isPivotal P (P.isPivotal_biadjunction f).symm

theorem ofStrict_identity (X : B) :
    (ofStrict P).dual (𝟙 X) = Ambi.identity X :=
  dual_eq_of_isPivotal P (d := ⟨.id X, .id X⟩)
    ⟨P.dual_id X, P.dual_id X, id_adj P X, id_adj P X⟩

theorem ofStrict_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ofStrict P).dual (f ≫ g) = ((ofStrict P).dual f).comp ((ofStrict P).dual g) :=
  dual_eq_of_isPivotal P ((P.isPivotal_biadjunction f).comp (P.isPivotal_biadjunction g))

/-- Pasting compatibility in the comparison-based formulation. -/
def ofStrictCompatible : Compatible (ofStrict P) where
  flip f := ofStrict_flip P f ▸ Ambi.refl _
  identity X := ofStrict_identity P X ▸ Ambi.refl _
  comp f g := ofStrict_comp P f g ▸ Ambi.refl _

theorem ofStrict_left (u : f ⟶ f) :
    ((ofStrict P).dual f).left u = P.leftTrace u := by
  simp only [ofStrict, Ambi.left, Ambi.ofBiadjunction, PlanarPivotal.biadjunction,
    PlanarPivotal.counit_ofEqRight, Bicategory.PlanarPivotal.leftTrace]

theorem ofStrict_right (u : f ⟶ f) :
    ((ofStrict P).dual f).right u = P.rightTrace u := by
  simp only [ofStrict, Ambi.right, Ambi.ofBiadjunction, PlanarPivotal.biadjunction,
    PlanarPivotal.unit_ofEqRight, Bicategory.PlanarPivotal.rightTrace,
    Category.assoc]

end Planar
end CatLib.TwoCategory.StateSum
