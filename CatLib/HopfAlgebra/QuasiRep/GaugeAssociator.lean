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

private theorem first_two (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    α₀ ((X.tensorAction Y J).rTensor Z.V t) = act (firstTwo J) (α₀ t) := by
  suffices h : (α₀).toLinearMap ∘ₗ (X.tensorAction Y J).rTensor Z.V =
      act (firstTwo J) ∘ₗ (α₀).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  change α₀ (X.tensorAction Y J (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
    act (firstTwo J) (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  rw [tensorAction_apply_tmul, tripleAction_apply]
  generalize J = p
  induction p using TensorProduct.inductionOn with
  | tmul a b => simp [firstTwo]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

private theorem delta_first (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    α₀ ((R.tensor X Y).tensorAction Z J t) = act (TensorLeg.deltaFirst R.delta J) (α₀ t) := by
  suffices h : (α₀).toLinearMap ∘ₗ (R.tensor X Y).tensorAction Z J =
      act (TensorLeg.deltaFirst R.delta J) ∘ₗ (α₀).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold fun x y z => ?_
  have h := (R.tensor X Y).tensorAction_apply_tmul Z J (x ⊗ₜ[k] y) z
  rw [eval_tensor, ← LinearMap.map_rTensor] at h
  refine (congrArg (α₀) h).trans ?_
  exact (TensorProduct.map_map_assoc (X.eval x) (Y.eval y) (Z.eval z) _).symm.trans
    (tripleAction_apply X Y Z _ x y z).symm

private theorem last_two (t : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    (Y.tensorAction Z J).lTensor X.V t = act (lastTwo J) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x a =>
    change x ⊗ₜ[k] Y.tensorAction Z J a = X.ρ 1 x ⊗ₜ[k] Y.tensorAction Z J a
    rw [map_one]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem delta_last (t : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    X.tensorAction (R.tensor Y Z) J t = act (deltaLast R.delta J) t := by
  suffices h : X.tensorAction (R.tensor Y Z) J =
      act (deltaLast R.delta J) from LinearMap.congr_fun h t
  refine TensorProduct.ext_threefold' fun x y z => ?_
  have h := X.tensorAction_apply_tmul (R.tensor Y Z) J x (y ⊗ₜ[k] z)
  rw [eval_tensor, ← LinearMap.map_lTensor] at h
  exact h.trans (tripleAction_apply X Y Z _ x y z).symm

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
  rw [delta_first, first_two, delta_last, last_two, restrict_associator]
  have h := congrArg (fun p => act p (α₀ t)) E.associator_twist_eq
  simp only [map_mul, Module.End.mul_apply] at h
  exact h

end CatLib.QuasiBialgebra.GaugeEquiv
