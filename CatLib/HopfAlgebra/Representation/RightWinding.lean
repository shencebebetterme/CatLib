/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:26:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.IntegerPower
public import CatLib.HopfAlgebra.Representation.Laws

/-! # Tensoring a representation with a character -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Coalgebra Hopf
open scoped TensorProduct

variable {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V]

/-- The right winding operator is an algebra endomorphism. -/
def rightWindHom (χ : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k H) χ).comp (Bialgebra.comulAlgHom k H))

theorem rightWindHom_apply (χ : H →ₐ[k] k) (a : H) :
    rightWindHom χ a = rightWind k H χ a := rfl

/-- The right unitor intertwines tensoring with a character and precomposition
with its right winding operator. -/
theorem rid_tensorRep_character (ρ : H →ₐ[k] Module.End k V) (χ : H →ₐ[k] k)
    (a : H) (z : V ⊗[k] k) :
    TensorProduct.rid k V
      (tensorRep ρ ((Algebra.lsmul k k k).comp χ) a z) =
    ρ (rightWindHom χ a) (TensorProduct.rid k V z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul v c =>
    rw [tensorRep_eq_sum, rightWindHom_apply, rightWind_apply k H χ (ℛ k a), map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [TensorProduct.map_tmul, TensorProduct.rid_tmul, AlgHom.comp_apply,
      Algebra.lsmul_apply, map_smul, LinearMap.smul_apply, smul_assoc]
    exact smul_comm _ _ _

end CatLib.HopfIndicator
