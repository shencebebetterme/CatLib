/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:00:43 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Morphisms

/-! # Classification of 2Vect algebras up to strong equivalence

The equivalence relation on algebras uses strong algebra maps inducing
equivalences of the underlying categories. Both directions are implemented
on representatives. They induce inverse bijections on equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory

universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace AlgebraObject
variable {A B : AlgebraObject k}

/-- An equivalence has a strong algebra map, including the invertible
multiplication and unit 2-cells, with an underlying equivalence of categories. -/
structure Comparison (A B : AlgebraObject k) where
  map : Map A B
  [isEquivalence : map.pure.hom.obj.IsEquivalence]

attribute [instance] Comparison.isEquivalence

/-- The functor of an algebra equivalence is strong monoidal. -/
def Comparison.restrict (e : Comparison A B) :
    LinearMonoidal.Comparison A.toMonoidal B.toMonoidal :=
  e.map.pure.toComparison

/-- A linear monoidal equivalence extends to an algebra equivalence. -/
def Comparison.extend (e : LinearMonoidal.Comparison A.toMonoidal B.toMonoidal) :
    Comparison A B where
  map := Map.lift e.toMap
  isEquivalence := inferInstanceAs e.equiv.functor.IsEquivalence

/-- This direction of the round trip includes actual invertible 2-cells
comparing the reconstructed multiplication and unit with the original ones. -/
def roundTrip (A : AlgebraObject k) : Comparison A.toMonoidal.toAlgebra A :=
  Comparison.extend A.toMonoidal.roundTrip

instance setoid : Setoid (AlgebraObject k) where
  r A B := Nonempty (Comparison A B)
  iseqv := {
    refl := fun _ => ⟨Comparison.extend (.refl _)⟩
    symm := fun ⟨e⟩ => ⟨Comparison.extend e.restrict.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨Comparison.extend (e.restrict.trans f.restrict)⟩ }

end AlgebraObject

namespace LinearMonoidal
variable {M N : LinearMonoidal k}

/-- Deligne extension of a linear monoidal equivalence between the
initial categories, using both monoidal round-trip comparisons. -/
def Comparison.lift (e : Comparison M N) : AlgebraObject.Comparison M.toAlgebra N.toAlgebra :=
  AlgebraObject.Comparison.extend ((M.roundTrip.trans e).trans N.roundTrip.symm)

instance setoid : Setoid (LinearMonoidal k) where
  r M N := Nonempty (Comparison M N)
  iseqv := {
    refl := fun _ => ⟨Comparison.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

end LinearMonoidal

/-- Equivalence classes of algebras in 2Vect are in bijection with
linear monoidal equivalence classes of finite semisimple categories
having bilinear tensor product. -/
def algebraClassEquiv (k : Type u) [Field k] [IsAlgClosed k] :
    Quotient (AlgebraObject.setoid (k := k)) ≃ Quotient (LinearMonoidal.setoid (k := k)) where
  toFun := Quotient.map AlgebraObject.toMonoidal (fun _ _ ⟨e⟩ => ⟨e.restrict⟩)
  invFun := Quotient.map LinearMonoidal.toAlgebra (fun _ _ ⟨e⟩ => ⟨e.lift⟩)
  left_inv := Quotient.ind fun A => Quotient.sound ⟨A.roundTrip⟩
  right_inv := Quotient.ind fun M => Quotient.sound ⟨M.roundTrip⟩

end CatLib.TwoCategory.TwoVect
