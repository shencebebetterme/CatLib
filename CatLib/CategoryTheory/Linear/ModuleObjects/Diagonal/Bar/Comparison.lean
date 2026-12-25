/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:03:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Maps
public import CatLib.CategoryTheory.Monoidal.TensorNerve.CoordinateChange
public import CatLib.Algebra.Cosimplicial.Tangent.Tensor


/-! # Cosimplicial comparisons of bar tensors with ordinary tensor powers
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
variable {G : Type*} [Ring G] [Bialgebra k G] (f : G →ₐc[k] H)
open CatLib.Cosimplicial SimplexCategory Simplicial
variable {l m n : ℕ}

variable (k H)

/-- Evaluation on intervals, in all degrees. -/
def comparison : Tangent.AlgebraIso (algebra k H) (endomorphisms U k) where
  app I := equiv k H I.len
  natural g x := (equiv_barAct g.toOrderHom x).symm

/-- Proposition 7 for the endomorphisms of the actual n-ary tensor powers
of the forgetful functor. -/
def powerComparison : Tangent.AlgebraIso (algebra k H) (powerAlgebra U k) :=
  (comparison k H).trans (algebraCoordinates U k)

variable {k H}

/-- Restriction corresponds to the centralizer subcomplex. -/
def restriction : Tangent.AlgebraIso (endomorphisms (pull 𝒱 f) k) (invariants f) where
  app I := restrictEquiv f I.len
  natural g x := Subtype.ext (restrictEquiv_act f g.toOrderHom x)

/-- The same comparison on ordinary tuples. -/
def powerRestriction : Tangent.AlgebraIso (powerAlgebra (pull 𝒱 f) k) (invariants f) :=
  (algebraCoordinates (pull 𝒱 f) k).symm.trans (restriction f)

/-- Proposition 7(2), invariants of the identity action. -/
abbrev powerIdentity (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] :
    Tangent.AlgebraIso (powerAlgebra (𝟭 (Modules k H)) k) (invariants (BialgHom.id k H)) :=
  powerRestriction (BialgHom.id k H)

end CatLib.ModuleObjects.Diagonal.Bar
