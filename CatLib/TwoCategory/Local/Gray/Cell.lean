/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:01:04 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.ComposeMap
public import CatLib.TwoCategory.Local.Gray.Whisker

/-! # The horizontal operations on right module 2-cells

The maps are strong, so a commutative module 2-cell square is
equivalently a square on the inverse comparisons. We lift the ambient
whiskerings, associator and both unitors along this description.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra.RightModule
variable {A W X Y Z : B} {S : Algebra G A} {M : S.RightModule X} {N : S.RightModule Y}
    {P : S.RightModule Z} {Q : S.RightModule W}

/-- The comparison of an identity is the canonical square. -/
theorem id_square (M : S.RightModule X) : M.id.act.symm = Square.unit (G.tensoringRight A).toPseudofunctor M.act := by
  have i : IsIdentity ((G.tensoringRight A).mapId X) :=
    ⟨_, (G.tensoringRight A).mapId_eq_eqToIso X⟩
  apply IsIdentity.unique (IsIdentity.transport _).symm
  unfold Square.unit
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact (i.right _).trans ((IsIdentity.transport _).trans (IsIdentity.transport _).symm)

/-- The comparison on a composite is a stacked pair of action squares. -/
theorem comp_square (F : M.Map N) (H : N.Map P) :
    (F.comp H).act.symm = Square.chain (G.tensoringRight A).toPseudofunctor F.act.symm H.act.symm := by
  change F.compSquare H = _
  apply Iso.ext
  simp only [Map.compSquare, Square.change, Square.chain, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id]

namespace Cell
variable {F H : M.Map N}

/-- The module 2-cell condition on inverse action comparisons. -/
theorem rev (u : F ⟶ H) :
    (G.tensoringRight A).map₂ u.cell ▷ N.act ≫ H.act.symm.hom =
      F.act.symm.hom ≫ M.act ◁ u.cell := by
  rw [← cancel_epi F.act.hom, ← Category.assoc, ← u.comm]
  simp

/-- A commuting square on inverse comparisons gives a module 2-cell. -/
def ofRev (u : F.hom ⟶ H.hom)
    (h : (G.tensoringRight A).map₂ u ▷ N.act ≫ H.act.symm.hom =
      F.act.symm.hom ≫ M.act ◁ u) : F ⟶ H where
  cell := u
  comm := by
    rw [← cancel_mono H.act.inv, Category.assoc, Category.assoc]
    erw [h]
    simp

/-- An invertible underlying 2-cell with compatible forward map
automatically has a compatible inverse. -/
def iso (u : F.hom ≅ H.hom)
    (h : (G.tensoringRight A).map₂ u.hom ▷ N.act ≫ H.act.symm.hom =
      F.act.symm.hom ≫ M.act ◁ u.hom) : F ≅ H where
  hom := ofRev u.hom h
  inv := ofRev u.inv (by
    rw [← cancel_epi ((G.tensoringRight A).map₂ u.hom ▷ N.act),
      ← Category.assoc, ← comp_whiskerRight, ← (G.tensoringRight A).map₂_comp,
      u.hom_inv_id, (G.tensoringRight A).map₂_id, id_whiskerRight, Category.id_comp,
      ← Category.assoc, h, Category.assoc, whiskerLeft_hom_inv, Category.comp_id])
  hom_inv_id := Cell.ext u.hom_inv_id
  inv_hom_id := Cell.ext u.inv_hom_id

/-- Left whiskering of strong module 2-cells. -/
def left (D : M.Map N) {J K : N.Map P} (u : J ⟶ K) : D.comp J ⟶ D.comp K :=
  ofRev (D.hom ◁ u.cell) (by
    rw [comp_square, comp_square]
    exact Square.left (G.tensoringRight A).toPseudofunctor D.act.symm J.act.symm K.act.symm u.cell (rev u))

/-- Right whiskering of strong module 2-cells. -/
def right (u : F ⟶ H) (J : N.Map P) : F.comp J ⟶ H.comp J :=
  ofRev (u.cell ▷ J.hom) (by
    rw [comp_square, comp_square]
    exact Square.right (G.tensoringRight A).toPseudofunctor F.act.symm J.act.symm H.act.symm u.cell (rev u))

/-- The associator on three module maps is the ambient associator. -/
def associator (D : M.Map N) (J : N.Map P) (K : P.Map Q) :
    (D.comp J).comp K ≅ D.comp (J.comp K) :=
  iso (α_ D.hom J.hom K.hom) (by
    rw [comp_square, comp_square, comp_square, comp_square]
    exact Square.assoc (G.tensoringRight A).toPseudofunctor D.act.symm J.act.symm K.act.symm)

/-- The left unitor on a module map. -/
def leftUnitor (D : M.Map N) : M.id.comp D ≅ D :=
  iso (λ_ D.hom) (by
    rw [comp_square, id_square]
    exact Square.lunit (G.tensoringRight A).toPseudofunctor D.act.symm)

/-- The right unitor on a module map. -/
def rightUnitor (D : M.Map N) : D.comp N.id ≅ D :=
  iso (ρ_ D.hom) (by
    rw [comp_square, id_square]
    exact Square.runit (G.tensoringRight A).toPseudofunctor D.act.symm)

end Cell
end Algebra.RightModule
end CatLib.TwoCategory.Gray
