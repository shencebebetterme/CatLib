/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:42:10 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.GaugeTensor

/-! # Gauge transformation of the associator

The tensor comparisons in the two paths around the monoidal functor
associativity diagram act by the four factors in the twist formula for Φ.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra.GaugeEquiv

open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
universe u v w
variable {k : Type u} {A : Type v} {B : Type w} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {Q : QuasiBialgebra k A} {R : QuasiBialgebra k B} (E : Q.GaugeEquiv R)

set_option backward.isDefEq.respectTransparency false

local notation "F" => restrict k E.e.toAlgHom
local notation "J" => E.twist.J.val

open TensorLeg

variable (X Y Z : FiniteModuleRep k B)
local notation "act" => tripleAction X Y Z
local notation "α₀" => TensorProduct.assoc k X.V Y.V Z.V

/-- Restricting Φ is the same as acting by the twisted associator. -/
theorem restrict_associator (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    Q.associatorEquiv ((F).obj X) ((F).obj Y) ((F).obj Z) t =
      act E.twist.twistedAssociator.val (α₀ t) := by
  suffices h : (Q.associatorEquiv ((F).obj X) ((F).obj Y) ((F).obj Z)).toLinearMap =
      act E.twist.twistedAssociator.val ∘ₗ (α₀).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun (x : X.V) (y : Y.V) (z : Z.V) => ?_
  refine (Q.associatorEquiv_apply ((F).obj X) ((F).obj Y) ((F).obj Z) x y z).trans ?_
  change _ = act E.twist.twistedAssociator.val (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  rw [tripleAction_apply, ← E.associator]
  let e := E.e.toAlgHom.toLinearMap
  change _ = TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z))
    (TensorProduct.map e (TensorProduct.map e e) Q.associator.val)
  rw [TensorProduct.map_map, ← TensorProduct.map_comp]
  rfl

/-- The equation defining the twisted associator, with no inverses left on the outside. -/
theorem associator_twist_eq :
    R.associator.val * TensorLeg.deltaFirst R.delta J * firstTwo J =
      deltaLast R.delta J * lastTwo J * E.twist.twistedAssociator.val := by
  let a := Units.map (TensorLeg.lastTwo.toMonoidHom) E.twist.J
  let b := Units.map (TensorLeg.deltaLast R.delta).toMonoidHom E.twist.J
  let c := Units.map (TensorLeg.deltaFirst R.delta).toMonoidHom E.twist.J
  let d := Units.map (TensorLeg.firstTwo.toMonoidHom) E.twist.J
  exact congrArg Units.val (show R.associator * c * d =
    b * a * (a⁻¹ * b⁻¹ * R.associator * c * d) by simp [← mul_assoc])

/-- The associativity diagram of the tensor comparison commutes on all vectors. -/
theorem tensorator_associativity (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    R.associatorEquiv X Y Z
      ((R.tensor X Y).tensorAction Z J ((X.tensorAction Y J).rTensor Z.V t)) =
    X.tensorAction (R.tensor Y Z) J
      ((Y.tensorAction Z J).lTensor X.V
        (Q.associatorEquiv ((F).obj X) ((F).obj Y) ((F).obj Z) t)) := by
  change act R.associator.val (α₀ _) = _
  rw [tensorAction_deltaFirst, tensorAction_firstTwo, tensorAction_deltaLast,
    tensorAction_lastTwo, restrict_associator]
  have h := congrArg (fun p => act p (α₀ t)) E.associator_twist_eq
  simp only [map_mul, Module.End.mul_apply] at h
  exact h

end CatLib.QuasiBialgebra.GaugeEquiv
