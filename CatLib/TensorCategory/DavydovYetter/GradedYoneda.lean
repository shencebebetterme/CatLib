/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:20:58 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.GradedUnit
public import CatLib.TensorCategory.DavydovYetter.YonedaProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Graded composition and units in Davydov–Yetter cohomology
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

variable {i j : ℕ}

def regradeClass (e : i = j) : H A B i ≃ₗ[k] H A B j := by
  subst j
  exact LinearEquiv.refl _ _

theorem regradeClass_classOf (e : i = j)
    (f : cycles k p A B i) (g : cycles k p A B j)
    (h : regradeTerm k A B e f.val = g.val) :
    regradeClass k p A B e (classOf k p A B i f) = classOf k p A B j g := by
  subst j
  have he : f = g := Subtype.ext h
  subst g
  rfl

/-- The class of the identity of a coefficient. -/
def identityClass : H A A 0 := classOf k p A A 0 (identityCycle k p A)

theorem yoneda_one (x : H A B m) :
    yoneda k p A B B m 0 x (identityClass k p B) = x := by
  obtain ⟨f, rfl⟩ := classOf_surjective k p A B m x
  rw [identityClass, yoneda_classOf]
  apply congrArg (classOf k p A B m)
  apply Subtype.ext
  rw [← cochainProduct_cycle]
  exact cochainProduct_one k p A B m f.val

theorem one_yoneda (x : H A B n) :
    regradeClass k p A B (Nat.zero_add n)
      (yoneda k p A A B 0 n (identityClass k p A) x) = x := by
  obtain ⟨f, rfl⟩ := classOf_surjective k p A B n x
  rw [identityClass, yoneda_classOf]
  apply regradeClass_classOf
  rw [← cochainProduct_cycle]
  exact one_cochainProduct k p A B n f.val

theorem yoneda_assoc (V : RelativeCenter F) (x : H A B m) (y : H B E n) (z : H E V i) :
    regradeClass k p A V (Nat.add_assoc m n i)
      (yoneda k p A E V (m+n) i (yoneda k p A B E m n x y) z) =
    yoneda k p A B V m (n+i) x (yoneda k p B E V n i y z) := by
  obtain ⟨x, rfl⟩ := classOf_surjective k p A B m x
  obtain ⟨y, rfl⟩ := classOf_surjective k p B E n y
  obtain ⟨z, rfl⟩ := classOf_surjective k p E V i z
  rw [yoneda_classOf, yoneda_classOf, yoneda_classOf, yoneda_classOf]
  apply regradeClass_classOf
  rw [← cochainProduct_cycle, ← cochainProduct_cycle, ← cochainProduct_cycle, ← cochainProduct_cycle]
  exact cochainProduct_assoc k p A B E m n V _ _ _

end CatLib.DavydovYetter.Bar
