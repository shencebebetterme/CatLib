/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:33:01 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FixedRankModules

/-! # Deformations of a semisimple module category over a multifusion category -/

@[expose] public section
noncomputable section
namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory DavydovYetter
attribute [local instance] endofunctorMonoidalCategory
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [MultifusionCategory k C] {M : Type*} [Category* M]
    [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Finite (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)
local instance : (CategoryTheory.Equivalence.refl : M ≌ M).functor.Linear k :=
  inferInstanceAs ((𝟭 M).Linear k)
local notation "F" => transport k C ((CategoryTheory.Equivalence.refl : M ≌ M))

include ss in
/-- The deformation cohomology in degree two of the action tensor functor is
zero, regardless of whether the finite semisimple module is indecomposable. -/
theorem action_subsingleton_H2 : Subsingleton (H2 F k) := by
  let (X Y : (endofunctors k M).FullSubcategory) := finiteDimensional k (split_of_isAlgClosed M k) ss X Y
  exact subsingleton_H2 k F

include ss in
/-- Every formal deformation of the module associativity and unit
comparisons has a gauge transformation whose constant term is the identity. -/
theorem action_formal_rigidity (x : FormalDeformation F) :
    ∃ e : formalLift F ≅ formalLift F,
      (∀ X, FormalSeries.coeff (e.hom.app X) 0 = 𝟙 ((F).obj X)) ∧ x.Trivializes e := by
  let := action_subsingleton_H2 k C ss
  exact FormalDeformation.rigidity_of_subsingleton_H2 k x

end CatLib.LinearAction
