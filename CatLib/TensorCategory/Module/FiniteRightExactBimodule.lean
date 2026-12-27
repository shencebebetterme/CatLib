/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:01:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.RightExactBimodule
public import CatLib.TensorCategory.Module.FiniteBimoduleEnd

/-! # Finiteness for the actual category of bimodule endofunctors

The equivalence with the relative center is linear and reverses
composition order. It transports both finiteness and separate right
exactness of composition to the original functors and transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open Functor.LaxMonoidal Functor.Monoidal
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 3072
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "B" => RightExactBimoduleFunctor k C D M.carrier M.carrier

/-- Identify right exact linear bimodule endofunctors with objects of the relative center.
The tensor structure on the target is reversed. -/
def centerEquivalence : B ≌ M.endCat :=
  M.toRightExact.asEquivalence.symm.trans (unmopEquiv M.endCat)

instance : M.centerEquivalence.functor.Linear k := by
  let e := M.toRightExact.asEquivalence
  let : e.functor.Linear k := inferInstanceAs (M.toRightExact.Linear k)
  let : e.inverse.Linear k := e.inverseLinear k
  exact inferInstanceAs ((e.inverse ⋙ unmopFunctor M.endCat).Linear k)

/-- The right exact bimodule endofunctors are an abelian category for the
original pointwise preadditive structure. -/
@[instance_reducible] def endAbelian : Abelian B := by
  let e := M.centerEquivalence
  let : HasFiniteProducts B := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

attribute [local instance] endAbelian

/-- Finiteness of the right exact bimodule endofunctor category. -/
theorem finiteRightExact : FiniteAbelianCategory k B :=
  FiniteAbelianCategory.ofLinearEquivalence k M.centerEquivalence

/-- Composition preserves finite colimits separately in each variable. -/
theorem composition_rightExact (X : B) :
    PreservesFiniteColimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorRight X) := by
  let G := M.toRightExact.asEquivalence.inverse
  let F := M.centerEquivalence.functor
  let : M.toRightExact.asEquivalence.functor.Monoidal := inferInstanceAs M.toRightExact.Monoidal
  let : G.Monoidal := M.toRightExact.asEquivalence.inverseMonoidal
  obtain ⟨l, r⟩ := M.endTensor_rightExact (F.obj X)
  constructor
  · let i : F ⋙ tensorRight (F.obj X) ≅ tensorLeft X ⋙ F :=
      NatIso.ofComponents (fun Y => (μIso G X Y).unmop)
        (fun f => congrArg (fun a => a.unmop) (μ_natural_right G X f))
    let : PreservesFiniteColimits (tensorLeft X ⋙ F) := preservesFiniteColimits_of_natIso i
    exact preservesFiniteColimits_of_reflects_of_preserves _ F
  · let i : F ⋙ tensorLeft (F.obj X) ≅ tensorRight X ⋙ F :=
      NatIso.ofComponents (fun Y => (μIso G Y X).unmop)
        (fun f => congrArg (fun a => a.unmop) (μ_natural_left G f X))
    let : PreservesFiniteColimits (tensorRight X ⋙ F) := preservesFiniteColimits_of_natIso i
    exact preservesFiniteColimits_of_reflects_of_preserves _ F

end CatLib.FiniteBimoduleCategory
