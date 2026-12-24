/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:59:09 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Factorization
public import CatLib.CategoryTheory.Homological.Bar.Degeneracy
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # An obstruction to literal factorization of cocycles

FGS Lemma 4.11 cannot in general hold before taking classes, even
for unit coefficients. Restriction along a degeneracy kills every
product of two one-cocycles. The coboundary of the composite of
two counits restricts to that same composite, which is epi.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)
local notation "c" => Comonad.ε (comonad p)
local notation "s" => Comonad.δ (comonad p)

/-- Insert a degeneracy in the bar representative of a two-cocycle. -/
def restrictTwo (f : cycles k p A E 2) : (G).obj ((G).obj A) ⟶ E :=
  (G).map ((s).app A) ≫ ((cyclesEquiv k p A E 2).symm f).val

theorem restrictTwo_product (g : cycles k p A B 1) (f : cycles k p B E 1) :
    restrictTwo k p A E (productCycle k p A B E 1 1 g f) = 0 := by
  let := comonad_additive p
  let : Epi ((c).app ((G).obj A)) := (L ((G).obj A)).epi
  let u := (cyclesEquiv k p A B 1).symm g
  let t := (cyclesEquiv k p B E 1).symm f
  erw [restrictTwo, productCycle, LinearEquiv.symm_apply_apply]
  change (G).map ((s).app A) ≫ CatLib.Bar.liftMap (G) 1 (X := A) u.val 1 ≫ t.val = 0
  erw [← assoc, CatLib.Bar.one_lift_normalized (G) u.val u.property, zero_comp]

/-- An explicit coboundary. -/
def degenerateCycle : cycles k p A A 2 :=
  cyclesEquiv k p A A 2 ⟨(R A).d 2 ≫ (c).app ((G).obj A) ≫ (c).app A, by
    change (R A).d 3 ≫ (R A).d 2 ≫ _ = 0
    rw [← assoc, (R A).square 2, zero_comp]⟩

theorem degenerateCycle_class :
    classOf k p A A 2 (degenerateCycle k p A) = 0 := by
  rw [degenerateCycle, ← cohomologyEquiv_classOf, (R A).classOf_boundary k A 1, map_zero]

theorem restrictTwo_degenerate :
    restrictTwo k p A A (degenerateCycle k p A) = (c).app ((G).obj A) ≫ (c).app A := by
  rw [restrictTwo, degenerateCycle, LinearEquiv.symm_apply_apply]
  exact CatLib.Bar.degeneracy_coboundary (G) A

/-- Whenever the coefficient is nonzero, this two-cocycle is not
the product of any two one-cocycles, with any middle object. -/
theorem degenerateCycle_not_oneProduct (hA : 𝟙 A ≠ 0) :
    ¬ OneProduct k p A 2 A (degenerateCycle k p A) := by
  rintro ⟨B, g, f, _, h⟩
  have t := restrictTwo_degenerate k p A
  rw [h, restrictTwo_product] at t
  let : Epi ((c).app ((G).obj A)) := (L ((G).obj A)).epi
  let : Epi ((c).app A) := (L A).epi
  exact hA (zero_of_epi_comp ((c).app A) (by
    erw [comp_id]
    exact zero_of_epi_comp ((c).app ((G).obj A)) t.symm))

end CatLib.DavydovYetter.Bar
