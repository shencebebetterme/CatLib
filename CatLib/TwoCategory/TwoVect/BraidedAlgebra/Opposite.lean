/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:09:40 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra

/-! # Opposite algebras in 2Vect

The opposite multiplication is the Deligne extension of the original
multiplication on reversed pairs. Its associator is the inverse associator
in reverse order. This keeps the same underlying 2-vector space.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
universe u
variable {k : Type u} [Field k]

namespace LinearMonoidal
variable (M : LinearMonoidal k)

/-- The monoidal structure with tensor `x ⊗ʳ y = y ⊗ x`. -/
@[instance_reducible] def reverseMonoidal : MonoidalCategory M.base.carrier where
  tensorObj x y := y ⊗ x
  tensorUnit := 𝟙_ M.base.carrier
  tensorHom f g := g ⊗ₘ f
  whiskerLeft x _ _ g := g ▷ x
  whiskerRight f y := y ◁ f
  associator x y z := (α_ z y x).symm
  leftUnitor x := ρ_ x
  rightUnitor x := λ_ x
  tensorHom_def f g := tensorHom_def' g f
  id_tensorHom_id x y := id_tensorHom_id y x
  tensorHom_comp_tensorHom f g h i := tensorHom_comp_tensorHom g f i h
  whiskerLeft_id x y := id_whiskerRight y x
  id_whiskerRight x y := whiskerLeft_id y x
  associator_naturality f g h := associator_inv_naturality h g f
  leftUnitor_naturality f := rightUnitor_naturality f
  rightUnitor_naturality f := leftUnitor_naturality f
  pentagon _ _ _ _ := pentagon_inv
  triangle x y := triangle_assoc_comp_right y x

/-- Additivity in each argument after swapping the whiskerings. -/
theorem reverseAdd : letI := M.reverseMonoidal; MonoidalPreadditive M.base.carrier := by
  let := M.reverseMonoidal
  exact ⟨M.preadditive.zero_whiskerRight, M.preadditive.whiskerLeft_zero,
    M.preadditive.add_whiskerRight, M.preadditive.whiskerLeft_add⟩

/-- Linearity in each argument after swapping the whiskerings. -/
theorem reverseLinear :
    letI := M.reverseMonoidal
    letI := reverseAdd M
    MonoidalLinear k M.base.carrier := by
  let := M.reverseMonoidal
  let := reverseAdd M
  exact ⟨fun x {_ _} r f => M.linear.smul_whiskerRight r f x,
    fun r {_ _} f x => M.linear.whiskerLeft_smul x r f⟩

/-- Reversing tensor order interchanges the two linearity laws. -/
def reverse : LinearMonoidal k where
  base := M.base
  monoidal := M.reverseMonoidal
  preadditive := reverseAdd M
  linear := reverseLinear M

theorem reverse_reverse : M.reverse.reverse = M := rfl

open Functor.LaxMonoidal

/-- Reversing both tensor orders sends a tensorator `μ x y` to `μ y x`. -/
def Comparison.reverse {M N : LinearMonoidal k} (e : Comparison M N) :
    Comparison M.reverse N.reverse where
  equiv := e.equiv
  additive := e.additive
  linear := e.linear
  monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := Functor.Monoidal.εIso e.equiv.functor
    μIso x y := Functor.Monoidal.μIso e.equiv.functor y x
    μIso_hom_natural_left := fun f y => μ_natural_right e.equiv.functor y f
    μIso_hom_natural_right := fun x g => μ_natural_left e.equiv.functor g x
    associativity := fun x y z => associativity_inv e.equiv.functor z y x
    left_unitality := fun x => right_unitality e.equiv.functor x
    right_unitality := fun x => left_unitality e.equiv.functor x }

end LinearMonoidal

variable [IsAlgClosed k]
namespace AlgebraObject
variable (A : AlgebraObject k)

/-- Opposite algebra on the same 2-vector space, with reversed multiplication. -/
def opposite : AlgebraObject k := A.toMonoidal.reverse.toAlgebra

/-- The new multiplication evaluated at `(x,y)` is the old one at `(y,x)`. -/
def oppositeMulIso : (onPairs A.opposite.algebra.mul).obj ≅
    CategoryTheory.Prod.swap A.base.carrier A.base.carrier ⋙ (onPairs A.algebra.mul).obj :=
  liftedMulIso A.toMonoidal.reverse.base

/-- The opposite has the same unit up to a canonical invertible 2-cell. -/
def oppositeUnitIso : A.opposite.algebra.unit ≅ A.algebra.unit :=
  (lineEquivalence A.base).functor.preimageIso (liftedUnitIso A.toMonoidal.reverse.base)

/-- Opposite is involutive up to strong algebra equivalence, with the
multiplication and unit constraints induced by the round-trip comparisons. -/
def doubleOpposite : Comparison A.opposite.opposite A :=
  Comparison.extend (A.opposite.toMonoidal.reverse.roundTrip.trans
    A.toMonoidal.reverse.roundTrip.reverse)

/-- Equivalent algebras have equivalent opposites. -/
def Comparison.opposite {A B : AlgebraObject k} (e : Comparison A B) :
    Comparison A.opposite B.opposite :=
  e.restrict.reverse.lift

end AlgebraObject
end CatLib.TwoCategory.TwoVect
