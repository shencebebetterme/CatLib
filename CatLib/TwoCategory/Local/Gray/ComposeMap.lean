/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:58:30 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Rotate

/-! # Composition of right module and local module maps

Stack the two squares expressing compatibility with the associator
and unitor. Distribution of the slot squares over stacking identifies
the result with the corresponding square for the composite. The same
calculation for the two crossings supplies locality.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra.RightModule
open RightPasting Square Crossing
variable {A X Y Z : B} {S : Algebra G A} {M : S.RightModule X} {N : S.RightModule Y}
    {P : S.RightModule Z}

namespace Map
variable (F : M.Map N) (H : N.Map P)

theorem two_comp :
    two M P (F.compSquare H) =
      Square.change (stack (two M N F.act.symm) (two N P H.act.symm))
        (twice F.hom H.hom) (Iso.refl _) := by
  unfold two compSquare
  rw [push_stack_change]
  have w : (G.tensoringRight A).map₂Iso (Iso.refl (F.hom ≫ H.hom)) ≪≫
        (G.tensoringRight A).mapComp F.hom H.hom =
      (G.tensoringRight A).mapComp F.hom H.hom := by
    apply Iso.ext
    simp
    exact Category.id_comp _
  erw [w, paste_change, Square.interchange]
  rfl

theorem product_comp :
    product M P (F.compSquare H) =
      Square.change (stack (product M N F.act.symm) (product N P H.act.symm))
        (twice F.hom H.hom) (Iso.refl _) := by
  unfold product compSquare
  rw [acrossLast_stack, paste_change, Square.interchange]

theorem insert_comp :
    insert M P (F.compSquare H) =
      Square.change (stack (insert M N F.act.symm) (insert N P H.act.symm))
        (Iso.refl _) (Iso.refl _) := by
  unfold insert compSquare
  rw [acrossUnit_stack, paste_change, Square.interchange]

theorem trivial_id (f : X ⟶ Y) : IsIdentity (trivial f) := by
  unfold trivial
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact (IsIdentity.transport _).trans (IsIdentity.transport _).symm

theorem trivial_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    trivial (f ≫ g) = stack (trivial f) (trivial g) :=
  IsIdentity.unique (trivial_id _) (stack_identity (trivial_id _) (trivial_id _))

theorem assoc_comp :
    two M P (F.compSquare H) ≪≫ whiskerRightIso M.assoc (F.hom ≫ H.hom) =
      whiskerLeftIso (G.R (G.R (F.hom ≫ H.hom) A) A) P.assoc ≪≫ product M P (F.compSquare H) := by
  rw [two_comp, product_comp]
  exact change_natural _ _ _ _ _ _ (Square.natural _ _ _ _ _ _ _
    ((assoc_iff M N F.act.symm).mp F.assoc) ((assoc_iff N P H.act.symm).mp H.assoc))

theorem unit_comp :
    insert M P (F.compSquare H) ≪≫ whiskerRightIso M.right (F.hom ≫ H.hom) =
      whiskerLeftIso (F.hom ≫ H.hom) P.right ≪≫ trivial (F.hom ≫ H.hom) := by
  rw [insert_comp, change_refl, trivial_comp]
  exact Square.natural _ _ _ _ _ _ _
    ((unit_iff M N F.act.symm).mp F.unit) ((unit_iff N P H.act.symm).mp H.unit)

/-- The composite of strong right module maps. -/
def comp : M.Map P where
  hom := F.hom ≫ H.hom
  act := (F.compSquare H).symm
  assoc := (assoc_iff M P (F.compSquare H)).mpr (F.assoc_comp H)
  unit := (unit_iff M P (F.compSquare H)).mpr (F.unit_comp H)

end Map

namespace Holonomy
variable {b : Braiding G} {k : S.Braided b}
    {h : M.Holonomy k} {t : N.Holonomy k} {r : P.Holonomy k}

/-- Composition of local maps uses the same comparison as for right modules. -/
def comp (F : h.Map t) (H : t.Map r) : h.Map r :=
  ⟨F.obj.comp H.obj, (compatible_iff h r _).mpr
    (compatible_comp h t r _ _ F.property H.property)⟩

end Holonomy
end Algebra.RightModule
end CatLib.TwoCategory.Gray
