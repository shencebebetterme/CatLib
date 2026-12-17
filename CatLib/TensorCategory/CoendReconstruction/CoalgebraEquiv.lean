/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:43:12 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Recovery
public import CatLib.TensorCategory.Tannaka.GroupLikes

/-! # The coefficient isomorphism respects counit and coproduct (EGNO 5.4.1) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Limits MatrixCoefficient WithConv
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "D" => WithConv (H →ₗ[k] k)
local notation "U" => forget k H
variable [HasCoend (bifunctor (forget k H))]
local notation "Q" => Coend (forget k H)

/-- Pairing after recovery amounts to testing the two dual actions. -/
theorem pair_recoverCoeff (a b : D) (z : Q ⊗[k] Q) :
    FiniteDual.pair a.ofConv b.ofConv
        (TensorProduct.map (recoverCoeff k H) (recoverCoeff k H) z) =
      FiniteDual.pair (evaluate U (dualAction k H a)) (evaluate U (dualAction k H b)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [TensorProduct.map_tmul, FiniteDual.pair_tmul, eval_recoverCoeff]
  | add _ _ h h' => rw [map_add, map_add, map_add, h, h']

theorem recoverCoeff_counit (z : Q) :
    Coalgebra.counit (R := k) (recoverCoeff k H z) = Coalgebra.counit (R := k) z := by
  change (1 : D).ofConv (recoverCoeff k H z) = evaluate U 1 z
  rw [eval_recoverCoeff, dualAction_one]

theorem recoverCoeff_comul (z : Q) :
    TensorProduct.map (recoverCoeff k H) (recoverCoeff k H) (Coalgebra.comul z) =
      Coalgebra.comul (R := k) (recoverCoeff k H z) := by
  apply FiniteDual.tensor_ext (fun a : D => a.ofConv) (fun b : D => b.ofConv)
    (functional_ext k H) (functional_ext k H)
  intro a b
  rw [pair_recoverCoeff, ← Tannaka.pair_mul a b, eval_recoverCoeff, dualAction_mul]
  exact pair_comul (F := U) _ _ z

/-- The original coalgebra is recovered without a finite-dimensionality hypothesis. -/
def coendEquiv : Q ≃ₗc[k] H where
  toLinearEquiv := LinearEquiv.ofBijective (recoverCoeff k H)
    ⟨recoverCoeff_injective k H, recoverCoeff_surjective k H⟩
  counit_comp := LinearMap.ext (recoverCoeff_counit k H)
  map_comp_comul := LinearMap.ext (recoverCoeff_comul k H)

theorem coendEquiv_coeff (a : D) (X : FiniteRightComodule k H)
    (φ : Module.Dual k X.obj) (x : X.obj) :
    a.ofConv (coendEquiv k H (coeff U X φ x)) = φ (a • x) :=
  recoverCoeff_coeff k H a X φ x

end CatLib.FiniteRightComodule
