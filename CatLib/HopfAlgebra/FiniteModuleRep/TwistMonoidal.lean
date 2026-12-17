/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:54:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.GaugeAction
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory
public import CatLib.HopfAlgebra.Quantum.QuantumGroup

/-! # A bialgebra twist gives a fiber functor (EGNO 5.14.4)

On the underlying vector spaces use the action of the two-tensor as
the tensor comparison. The two paths in the associativity diagram act
by the two sides of the twist equation. This direction works without
finite-dimensionality of the algebra or an antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]
local notation "Q" => QuasiBialgebra.ofBialgebra k H
local notation "U" => forget k H
local notation "Δ" => comul (R := k) (A := H)

private theorem assoc_product (t : H ⊗[k] H) :
    TensorProduct.assoc k H H H ((Δ).rTensor H t * (t ⊗ₜ[k] (1 : H))) =
      TensorLeg.deltaFirst (Q).delta t * TensorLeg.firstTwo t := by
  have ht : (Algebra.TensorProduct.assoc k k k H H H) (t ⊗ₜ[k] (1 : H)) =
      TensorLeg.firstTwo t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [TensorLeg.firstTwo]
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, map_add]
  exact (map_mul (Algebra.TensorProduct.assoc k k k H H H) _ _).trans
    (congrArg (fun z => TensorLeg.deltaFirst (Q).delta t * z) ht)

variable (X Y Z : FiniteModuleRep k H)
local notation "act" => QuasiBialgebra.tripleAction X Y Z
local notation "α₀" => TensorProduct.assoc k X.V Y.V Z.V

/-- Evaluate the left-associated composite of the tensor comparisons. -/
theorem twist_left_path (p : H ⊗[k] H) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    α₀ ((tensor X Y).tensorAction Z p ((X.tensorAction Y p).rTensor Z.V t)) =
      act (TensorProduct.assoc k H H H ((Δ).rTensor H p * (p ⊗ₜ[k] (1 : H)))) (α₀ t) := by
  rw [assoc_product, map_mul, Module.End.mul_apply]
  change α₀ (((Q).tensor X Y).tensorAction Z p _) = _
  rw [QuasiBialgebra.tensorAction_deltaFirst, QuasiBialgebra.tensorAction_firstTwo]

/-- Evaluate the right-associated composite of the tensor comparisons. -/
theorem twist_right_path (p : H ⊗[k] H) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    X.tensorAction (tensor Y Z) p ((Y.tensorAction Z p).lTensor X.V (α₀ t)) =
      act ((Δ).lTensor H p * ((1 : H) ⊗ₜ[k] p)) (α₀ t) := by
  rw [map_mul, Module.End.mul_apply]
  change X.tensorAction ((Q).tensor Y Z) p _ = _
  rw [QuasiBialgebra.tensorAction_deltaLast, QuasiBialgebra.tensorAction_lastTwo]
  rfl

variable (J : (H ⊗[k] H)ˣ) (hJ : IsBialgebraTwist k J)

/-- The tensor comparison given by the action of a bialgebra twist. -/
@[instance_reducible] def twistMonoidal : (U).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun X Y => (QuasiBialgebra.tensorActionEquiv J X Y).toModuleIso
    μIso_hom_natural_left := fun f Y =>
      ModuleCat.hom_ext (QuasiBialgebra.tensorAction_naturality J.val f (𝟙 Y))
    μIso_hom_natural_right := fun X f =>
      ModuleCat.hom_ext (QuasiBialgebra.tensorAction_naturality J.val (𝟙 X) f)
    associativity := fun X Y Z => by
      refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
      exact (twist_left_path k H X Y Z J.val t).trans
        ((congrArg (fun p => QuasiBialgebra.tripleAction X Y Z p
          (TensorProduct.assoc k X.V Y.V Z.V t)) hJ.cocycle.symm).trans
            (twist_right_path k H X Y Z J.val t).symm)
    left_unitality := fun X => by
      refine ModuleCat.hom_ext (TensorProduct.ext' fun (r : k) (x : X.V) => ?_)
      change TensorProduct.lid k X.V (r ⊗ₜ[k] x) =
        TensorProduct.lid k X.V ((Q).unit.tensorAction X J.val (r ⊗ₜ[k] x))
      rw [(Q).tensorAction_unit_left X J.val hJ.counit_left]
      rfl
    right_unitality := fun X => by
      refine ModuleCat.hom_ext (TensorProduct.ext' fun (x : X.V) (r : k) => ?_)
      change TensorProduct.rid k X.V (x ⊗ₜ[k] r) =
        TensorProduct.rid k X.V (X.tensorAction (Q).unit J.val (x ⊗ₜ[k] r))
      rw [(Q).tensorAction_unit_right X J.val hJ.counit_right]
      rfl }

theorem twistMonoidal_ε :
    letI := twistMonoidal k H J hJ
    ε U = 𝟙 _ := rfl

theorem twistMonoidal_μ_apply (X Y : FiniteModuleRep k H) (t : X.V ⊗[k] Y.V) :
    letI := twistMonoidal k H J hJ
    (μ U X Y).hom t = X.tensorAction Y J.val t := rfl

/-- Twisting preserves all the data of a fiber functor on the underlying vector spaces. -/
theorem twist_isFiberFunctor :
    letI := twistMonoidal k H J hJ
    IsFiberFunctor k U := isFiberFunctor k H

end CatLib.FiniteModuleRep
