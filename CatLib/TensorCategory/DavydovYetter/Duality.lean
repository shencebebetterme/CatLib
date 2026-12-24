/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:13:23 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.TensorCategory.Center.RelativeRigid
public import CatLib.CategoryTheory.Homological.Relative.TensorExt
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reducing Davydov–Yetter cohomology to a unit coefficient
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
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)


local notation "J" => 𝟙_ (RelativeCenter F)
variable (n : ℕ)

/-- FGS (51), moving the second coefficient to the first slot. -/
def toUnit :
    (complex k p A B).homology n ≃ₗ[k] (complex k p (A ⊗ ᘁB) (J)).homology n :=
  (relativeExtEquiv k p A B n).symm.trans
    ((CatLib.Bar.toUnit p.adjunction k A B n).trans (relativeExtEquiv k p _ _ n))

/-- FGS (51), moving the first coefficient to the second slot. -/
def fromUnit :
    (complex k p A B).homology n ≃ₗ[k] (complex k p (J) (B ⊗ Aᘁ)).homology n :=
  (relativeExtEquiv k p A B n).symm.trans
    ((CatLib.Bar.fromUnit p.adjunction k A B n).trans (relativeExtEquiv k p _ _ n))

end CatLib.DavydovYetter.Bar
