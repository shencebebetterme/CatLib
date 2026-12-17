/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:36:39 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Splitting
public import Mathlib.CategoryTheory.Bicategory.Basic

/-! # Descent of 2-cells along a condensation

For a condensation `c : P → X`, each 1-cell `a : G ⟶ X` is a retract
of `(a ≫ c.g) ≫ c.f`. Naturality along this retract determines a
transformation between postcomposition functors from its components
at 1-cells factoring through `c.f`.
-/

@[expose] public section
namespace CatLib.TwoCategory.Condensation
open CategoryTheory Bicategory
universe w v u

variable {B : Type u} [Bicategory.{w,v} B] {G P X Y : B} {p q : X ⟶ Y}
    (c : Condensation P X)

/-- Insert the retract `𝟙 X ⟶ c.g ≫ c.f ⟶ 𝟙 X` around the 2-cell
`c.g ◁ u` to obtain a 2-cell from `p` to `q`. -/
def descend (u : c.f ≫ p ⟶ c.f ≫ q) : p ⟶ q :=
  𝟙 p ⊗≫ c.retraction.i ▷ p ⊗≫ c.g ◁ u ⊗≫ c.retraction.r ▷ q ⊗≫ 𝟙 q

/-- Descent is a left inverse to whiskering by `c.f`. -/
@[simp] theorem descend_whisker (v : p ⟶ q) : c.descend (c.f ◁ v) = v :=
  c.recover_whiskerLeft v

/-- If `T` agrees with whiskering by `u` on the image of
`postcomp G c.f`, its component at any `a` is `a ◁ c.descend u`. -/
theorem whisker_descend (u : c.f ≫ p ⟶ c.f ≫ q)
    (T : postcomp G p ⟶ postcomp G q)
    (h : ∀ b : G ⟶ P, T.app (b ≫ c.f) =
      (α_ b c.f p).hom ≫ b ◁ u ≫ (α_ b c.f q).inv)
    (a : G ⟶ X) : a ◁ c.descend u = T.app a := by
  let i : a ⟶ (a ≫ c.g) ≫ c.f := 𝟙 a ⊗≫ a ◁ c.retraction.i ⊗≫ 𝟙 _
  let r : (a ≫ c.g) ≫ c.f ⟶ a := 𝟙 _ ⊗≫ a ◁ c.retraction.r ⊗≫ 𝟙 a
  have ir : i ≫ r = 𝟙 a := by
    calc
      _ = 𝟙 a ⊗≫ a ◁ (c.retraction.i ≫ c.retraction.r) ⊗≫ 𝟙 a := by
        unfold i r
        bicategory
      _ = _ := by rw [c.retraction.retract]; bicategory
  have nat : i ▷ p ≫ T.app ((a ≫ c.g) ≫ c.f) = T.app a ≫ i ▷ q :=
    T.naturality i
  calc
    _ = (i ▷ p ≫ T.app ((a ≫ c.g) ≫ c.f)) ≫ r ▷ q := by
      rw [h]
      unfold i r descend
      bicategory
    _ = _ := by
      rw [nat]
      erw [Category.assoc, ← comp_whiskerRight, ir, id_whiskerRight, Category.comp_id]

end CatLib.TwoCategory.Condensation
