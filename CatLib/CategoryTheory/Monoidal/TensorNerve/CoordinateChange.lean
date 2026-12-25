/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:19:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Linked
public import CatLib.Algebra.Cosimplicial.Tangent.HComparison
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Independence of interval diagrams and tuple coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Cosimplicial

variable (F : C ⥤ D) [F.Monoidal]

/-- Ordinary automorphisms of tensor powers have the same cosimplicial structure. -/
def groupCoordinates : GroupIso (automorphisms F) (powerGroup F) where
  app I := autPower F I.len
  natural f x := powerGroup_natural F f x

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]
  [MonoidalPreadditive D] [MonoidalLinear R D]

/-- The isomorphism on endomorphism algebras respects all order maps. -/
def algebraCoordinates : Tangent.AlgebraIso (endomorphisms F R) (powerAlgebra F R) where
  app I := endPower F I.len R
  natural f x := powerAlgebra_natural F R f x

/-- Tensor power automorphisms are the units of the endomorphism algebras. -/
def unitsCoordinates : GroupIso (units (powerAlgebra F R)) (powerGroup F) where
  app I := Aut.unitsEndEquivAut (power F I.len)
  natural f x := aut_toEnd_injective (powerGroup_toEnd F R f (Aut.unitsEndEquivAut _ x))

/-- The corresponding identification in interval coordinates. -/
def diagramUnits : GroupIso (units (endomorphisms F R)) (automorphisms F) where
  app I := Aut.unitsEndEquivAut (total F (Fin (I.len+1)))
  natural _ _ := rfl

/-- Linear isomorphism on additive cohomology, preserving the graded algebra. -/
def powerCohomology (m : ℕ) :
    Tangent.H (endomorphisms F R) m ≃ₗ[R] Tangent.H (powerAlgebra F R) m :=
  (algebraCoordinates F R).cohomology m

theorem powerCohomology_cup {m n k : ℕ} (p : m+n=k)
    (x : Tangent.H (endomorphisms F R) m) (y : Tangent.H (endomorphisms F R) n) :
    powerCohomology F R k (Tangent.cupH _ p x y) =
      Tangent.cupH _ p (powerCohomology F R m x) (powerCohomology F R n y) :=
  (algebraCoordinates F R).cohomology_cup p x y

end CatLib.TensorNerve
