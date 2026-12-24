/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:57:24 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.YonedaProduct
public import CatLib.CategoryTheory.Homological.Bar.DimensionShift
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Dimension shifting in the centralizer of a functor

Any positive-degree class factors through a syzygy, with the
right factor uniquely determined after the universal class is fixed.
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

/-- The syzygies computed with the central adjunction. -/
abbrev syzygy : RelativeCenter F := (R A).syzygy m

/-- A class with the m-th syzygy as its target. -/
def universal : H A (syzygy p A m) m :=
  cohomologyEquiv k p A _ m
    (Augmented.extension k (L A) (Q := R (syzygy p A m)) m (Iso.refl _))

/-- The m-fold dimension shift in DY cohomology. -/
def dimensionShift (hn : 0 < n) :
    H (syzygy p A m) E n ≃ₗ[k] H A E (m+n) :=
  ((cohomologyEquiv k p _ E n).symm.trans
    (Augmented.dimensionShift k (L A) (L (syzygy p A m)) m n
      (Iso.refl _) E hn)).trans (cohomologyEquiv k p A E (m+n))

theorem dimensionShift_apply (hn : 0 < n) (x : H (syzygy p A m) E n) :
    dimensionShift k p A E m n hn x =
      yoneda k p A (syzygy p A m) E m n (universal k p A m) x := by
  obtain ⟨y, rfl⟩ := (cohomologyEquiv k p (syzygy p A m) E n).surjective x
  rw [universal, yoneda_comparison, dimensionShift, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (cohomologyEquiv k p A E (m+n))
    (Augmented.dimensionShift_apply k (L A) (L (syzygy p A m)) m n (Iso.refl _) hn y)

theorem factor (hn : 0 < n) (x : H A E (m+n)) :
    ∃! y, yoneda k p A (syzygy p A m) E m n (universal k p A m) y = x := by
  simp_rw [← dimensionShift_apply k p A E m n hn]
  exact (dimensionShift k p A E m n hn).toEquiv.bijective.existsUnique x

end CatLib.DavydovYetter.Bar
