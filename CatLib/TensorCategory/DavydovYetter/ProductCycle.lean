/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:36:25 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Cocycles
public import CatLib.TensorCategory.DavydovYetter.ProductFormula
public import CatLib.CategoryTheory.Homological.Bar.ProductClass
public import CatLib.CategoryTheory.Homological.Bar.MonadTerm
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Products of conventional Davydov–Yetter cocycles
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
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)

theorem comonad_additive : (G).toFunctor.Additive :=
  CatLib.Bar.comonadAdditive p.adjunction

attribute [local instance] comonad_additive

/-- The cocycle obtained by filling (19) with the explicit signed lift. -/
def barProduct (g : (R A).cocycles k B m) (f : (R B).cocycles k E n) :
    (R A).cocycles k E (m+n) :=
  (CatLib.Bar.yonedaLift (G) m g.val g.property).product k f

/-- The product on cocycles, transported through the comparison. -/
def productCycle (g : cycles k p A B m) (f : cycles k p B E n) :
    cycles k p A E (m+n) :=
  cyclesEquiv k p A E (m+n)
    (barProduct k p A B E m n ((cyclesEquiv k p A B m).symm g)
      ((cyclesEquiv k p B E n).symm f))

theorem productCycle_comparison (g : (R A).cocycles k B m) (f : (R B).cocycles k E n) :
    productCycle k p A B E m n (cyclesEquiv k p A B m g) (cyclesEquiv k p B E n f) =
      cyclesEquiv k p A E (m+n) (barProduct k p A B E m n g f) := by
  rw [productCycle, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **FGS Theorem 4.12** for arbitrary central coefficients and degrees.
The formula is the actual family of the product cocycle, before
taking its cohomology class. -/
theorem productCycle_apply (g : cycles k p A B m) (f : cycles k p B E n) :
    (productCycle k p A B E m n g f).val.val = signedConcat g.val.val f.val.val := by
  obtain ⟨g, rfl⟩ := (cyclesEquiv k p A B m).surjective g
  obtain ⟨f, rfl⟩ := (cyclesEquiv k p B E n).surjective f
  rw [productCycle_comparison]
  exact product_formula p A B E (m := m) (n := n) g.val f.val

end CatLib.DavydovYetter.Bar
