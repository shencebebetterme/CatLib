/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:40:17 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Dual

/-! # The module action read from a relative crossing
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)
open WithConv QuantumDouble
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "F" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "D" => WithConv (Module.Dual k H)
local instance finiteReverseDual : FiniteDimensional k (A) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k (Coopposite H))).symm

omit [FiniteDimensional k H] in
/-- Apply a functional to a coaction coefficient, in the original convention on H. -/
theorem contract_left (V : FiniteRightComodule k (Coopposite H)) (f : A) (v : V.obj) :
    contractLeft V.obj (show H →ₗ[k] k from f.ofConv) (V.leftCoaction.coact v) = f • v := by
  have e : finiteRational.contract V.obj f.ofConv (V.coaction.coact v) = f • v :=
    finiteRational.contract_coact (WithConv.linearEquiv k (Module.Dual k (Coopposite H))) V f v
  refine Eq.trans ?_ e
  change finiteRational.contract V.obj f.ofConv
    (TensorProduct.comm k (Coopposite H) V.obj
      (TensorProduct.comm k V.obj (Coopposite H) (V.coaction.coact v))) = _
  rw [TensorProduct.comm_comm]

variable (V : FiniteModuleRep k (ReverseDual k H))

/-- The equivalence preserves the original vector space. -/
def moduleSpace : ((F).obj V).1 ≃ₗ[k] V.V := FiniteModuleRep.underlyingEquiv k (A) V

/-- The formula in the proof of FGS Lemma 5.1, evaluated on an arbitrary vector. -/
theorem module_action (f : A) (v : ((F).obj V).1) :
    moduleSpace k H V (contractLeft ((F).obj V).1 (show H →ₗ[k] k from f.ofConv)
      (coefficient k H ((F).obj V) v)) = V.ρ f (moduleSpace k H V v) := by
  let X := (representationEquivalence k (Coopposite H)).inverse.obj V
  have h := (congrArg (contractLeft X.obj (show H →ₗ[k] k from f.ofConv))
      (coefficient_central k H X v)).trans (contract_left k H X f v)
  exact congrArg (moduleSpace k H V) h

end CatLib.DavydovYetter.Hopf
