/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:12:56 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Complex
public import CatLib.TensorCategory.Center.RelativeDimensionAbelian
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Finite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Davydov–Yetter cohomology as relative Ext

Here the resolution for the relative center is constructed from
the adjunction. There is no hypothesis about absolute projectives
in the center, or about the existence of a decomposition into simples.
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

open HopfDouble

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : Relative F) (A B : RelativeCenter F)

/-- FGS Theorem 1 and Corollary 4.7, with a chosen centralizer. -/
def relativeExtEquiv (n : ℕ) :
    CatLib.Bar.relativeExt p.adjunction A k B n ≃ₗ[k]
      (complex k p A B).homology n :=
  cohomologyEquiv k p A B n

variable (F) in
/-- The coend existence assumption of GHS Theorem 3.11 supplies the
centralizer used by the comparison. -/
def ofCoends [∀ P : D, HasCoend (integrand (F ⋙ tensorLeft P) F)] : Relative F :=
  fun P => (coend_iff (A := F ⋙ tensorLeft P) (B := F) |>.mpr inferInstance).some

section Finite
variable (K : Type*) [Field K] [Abelian C] [Linear K C] [FiniteAbelianCategory K C]
  [Linear K D] [MonoidalLinear K D] [F.Additive] [F.Linear K] [PreservesFiniteColimits F]

/-- The finite version requires only a finite source and a right exact
linear strong monoidal functor. The target can have infinite length. -/
def finiteRelativeExtEquiv (n : ℕ) :
    CatLib.Bar.relativeExt (finiteRelative K F).adjunction A K B n ≃ₗ[K]
      (complex K (finiteRelative K F) A B).homology n :=
  relativeExtEquiv K (finiteRelative K F) A B n

end Finite

end CatLib.DavydovYetter.Bar
