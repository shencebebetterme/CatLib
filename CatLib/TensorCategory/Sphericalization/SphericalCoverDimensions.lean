/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalCoverAbelian
public import CatLib.TensorCategory.Sphericalization.SimpleSigns

/-! # Simple objects of the spherical cover

An involution on a simple lift is either the identity or its negative. The
two choices give distinct simple lifts of each simple object downstairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.SphericalCover

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] (j : 𝟭 C ≅ doubleDual C)

def signScalar (b : Bool) : ℂ := if b then -1 else 1

/-- A simple downstairs can be lifted with either choice of sign. -/
abbrev uniform (b : Bool) (X : C) : SphericalCover (fourthSquare j) := Signs.uniform ℂ j b X

@[simp] theorem uniform_involution (b : Bool) (X : C) :
    involution j (uniform j b X) = signScalar b • 𝟙 X := Signs.uniform_involution ℂ j b X

theorem uniform_component (b : Bool) (X : C) :
    (uniform j b X).lift.1.hom = signScalar b • j.hom.app X := Signs.uniform_component ℂ j b X

/-- Each of the two signs gives a fully faithful copy of the underlying category. -/
abbrev uniformFunctor (b : Bool) : C ⥤ SphericalCover (fourthSquare j) := Signs.uniformFunctor ℂ j b

variable [Abelian (SphericalCover (fourthSquare j))] [(forget (fourthSquare j)).Additive]
  [(forget (fourthSquare j)).PreservesMonomorphisms]

instance uniform_simple (b : Bool) (X : C) [Simple X] : Simple (uniform j b X) :=
  Signs.uniform_simple ℂ j b X

omit [(forget (fourthSquare j)).PreservesMonomorphisms] in
/-- A simple lift has a single sign because the product of its two signed
involution factors is zero. -/
theorem exists_uniform_iso (A : SphericalCover (fourthSquare j)) [Simple A] :
    ∃ b : Bool, Nonempty (A ≅ uniform j b A.obj) := Signs.exists_uniform_iso ℂ j A

omit [(forget (fourthSquare j)).PreservesMonomorphisms] in
/-- Forgetting a simple of the cover gives a simple of the base. -/
theorem simple_underlying (A : SphericalCover (fourthSquare j)) [Simple A] : Simple A.obj :=
  Signs.simple_underlying ℂ j A

/-- Signed base simples label the entire cover. -/
def signedSimpleEquiv : (Bool × SimpleClass C) ≃ SimpleClass (SphericalCover (fourthSquare j)) :=
  Signs.signedSimpleEquiv ℂ j

/-- A representative at a signed label is isomorphic to its defining lift. -/
def signedRepIso (b : Bool) (i : SimpleClass C) :
    (signedSimpleEquiv j (b,i)).rep ≅ uniform j b i.rep :=
  Signs.signedRepIso ℂ j b i

end CatLib.SphericalCover
