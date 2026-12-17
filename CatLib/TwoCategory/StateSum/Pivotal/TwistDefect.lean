/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:06:38 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.SurfaceRibbon

/-! # Measuring the difference between the two cuts

The open twist composite has a mate on the original strand. Inserting
this endomorphism in a planar trace accounts for the change of cut,
even before imposing the surface ribbon condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

namespace Ambi
variable {B : Type*} [Bicategory B] {X Y : B} {p : X ⟶ Y} {r : Y ⟶ X}
    (a : Ambi p) (U : 𝟙 Y ⟶ r ≫ p) (C : r ≫ p ⟶ 𝟙 Y)

/-- The mate on `p` of the two twists on `p*`. -/
def twistDefect : p ⟶ p :=
  (conjugateEquiv a.out a.out).symm (a.over U ≫ a.under C)

theorem twistDefect_eq_id :
    a.twistDefect U C = 𝟙 p ↔ a.over U ≫ a.under C = 𝟙 a.star := by
  rw [twistDefect, Equiv.symm_apply_eq, Bicategory.conjugateEquiv_id]

/-- The trace with the defect inserted is the trace using the transported bends. -/
theorem right_defect (v : p ⟶ p) :
    a.right (v ≫ a.twistDefect U C) = U ≫ r ◁ v ≫ C := by
  have hv := a.cap a (a.twistDefect U C)
  rw [twistDefect, Equiv.apply_symm_apply] at hv
  symm
  calc
    _ = (a.back.unit ≫ a.over U ▷ p) ≫ r ◁ v ≫ (a.under C ▷ p ≫ a.out.counit) := by
      rw [unit_over, under_counit]
    _ = _ := by
      simp only [Category.assoc, ← whisker_exchange_assoc, right, whiskerLeft_comp, twistDefect]
      rw [← Category.assoc (a.over U ▷ p), ← comp_whiskerRight, ← hv]

end Ambi

namespace Surface
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (S : Surface G) {X Y : B} {f : X ⟶ Y}

/-- The defect of the ribbon equation on the object mate `f#`. -/
def defect (f : X ⟶ Y) : (S.sharp X Y).obj f ⟶ (S.sharp X Y).obj f :=
  (S.planar.dual ((S.sharp X Y).obj f)).twistDefect
    (S.cup (S.planar.dual f)) (S.cap (S.planar.dual f))

/-- The circular wrinkle computation with the defect still present. -/
theorem right_defect (u : f ⟶ f) :
    (S.planar.dual ((S.sharp X Y).obj f)).right ((S.sharp X Y).map u ≫ S.defect f) =
      S.turnRegion ((S.planar.dual f).left u) :=
  ((S.planar.dual _).right_defect _ _ _).trans
    ((S.planar.dual f).turn_trace (S.sharp X X) (objectMate_id (S.positive X))
      (objectMate_comp (S.positive X) (S.positive Y) (S.positive X) f (S.planar.dual f).star)
      u _ (objectMate_comp_left _ _ _ u _)).symm

variable {S} (d : S.FoldAdjoints)
include d in
/-- Inserting a lift of the defect at the target moves the cut to the source. -/
theorem FoldAdjoints.backCap_defect {w : f ⟶ f}
    (hw : (S.sharp X Y).map w = S.defect f) (u : f ⟶ f) :
    S.backCap (u ≫ w) = S.back u := by
  rw [S.backCap_sharp, Functor.map_comp, hw, S.right_defect u,
    ← S.backCap_turnRegion, ← d.back_eq, ← S.back_left u]

end Surface
end CatLib.TwoCategory.StateSum
