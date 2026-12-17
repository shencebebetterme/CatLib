/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:14:15 +08:00
-/
module

public import CatLib.Modular.WZW.SimpleWeightMultiplicity

/-! # Highest left coefficients in a diagonal tensor product

Fix a highest coefficient on the left simple. A tensor of the same
weight has a weight-zero coefficient on the right. If the highest
Dynkin coordinate at i is zero, there is no left weight one simple
root below the top, so the coefficient intertwines the raising operator.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig WeightModule DynkinType
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {t : DynkinType} {k : ℕ}
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k

/-- Reflection sends this putative weight strictly above the highest weight. -/
theorem Weight.proj_below_top_zero (a : Weight t k) (i : I) (hi : a.val i = 0)
    (x : a.alcoveModule.obj.V) :
    a.alcoveModule.p.proj (a.degree - t.cartan i) x = 0 := by
  let y := a.alcoveModule.p.proj (a.degree - t.cartan i) x
  let w := Weyl.word a.alcoveModule a.alcoveModule_integral [i]
  have hd : Weyl.degree (D) [i] (a.degree - t.cartan i) = a.degree + t.cartan i := by
    funext j
    rw [Weyl.degree_cons, Weyl.degree_nil, reflectedDegree, Pi.sub_apply, Pi.sub_apply,
      t.cartan_diag, Pi.add_apply, show (D).A j i = t.cartan i j from rfl]
    simp only [Weight.degree, hi, Nat.cast_zero]
    ring
  have h : a.alcoveModule.p.proj (a.degree + t.cartan i) (w x) = w y := by
    rw [← hd]
    exact Weyl.word_proj a.alcoveModule_integral [i] _ x
  apply w.injective
  rw [map_zero, ← h]
  apply a.alcoveModule.p.basis.ext_elem
  intro j
  have ne : a.alcoveModule.p.degree j ≠ a.degree + t.cartan i := by
    intro he
    have lt : t.height a.degree < t.height (a.alcoveModule.p.degree j) := by
      rw [he, map_add, height_simple]
      have := t.d_pos i
      omega
    exact lt.ne (congrArg t.height (a.eq_of_height_ge a.alcoveVector_highest
      (by simp) (a.alcoveModule.p.basis.ne_zero j) lt.le))
  rw [WeightBasis.proj_repr, ite_eq_right ne, map_zero, Finsupp.zero_apply]

namespace DynkinType
variable (X Y : t.WeightModules k)
local notation "T" => WeightModule.tensor X Y

/-- Evaluate the left tensor factor at a single basis coordinate. -/
def leftCoeff (u : X.Index) : (T).obj.V →ₗ[ℂ] Y.obj.V :=
  (Finsupp.lapply u).comp (TensorProduct.equivFinsuppOfBasisLeft X.p.basis).toLinearMap

theorem leftCoeff_tmul (u : X.Index) (x : X.obj.V) (y : Y.obj.V) :
    leftCoeff X Y u (x ⊗ₜ[ℂ] y) = X.p.basis.repr x u • y :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply X.p.basis x y u

theorem leftCoeff_repr (u : X.Index) (v : (T).obj.V) (j : Y.Index) :
    Y.p.basis.repr (leftCoeff X Y u v) j = X.p.basis.repr (rightCoeff X Y v j) u := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [leftCoeff_tmul, rightCoeff_tmul, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem leftCoeff_zero_degree (u : X.Index) {v : (T).obj.V}
    (hv : (T).p.proj (X.p.degree u) v = v) :
    Y.p.proj 0 (leftCoeff X Y u v) = leftCoeff X Y u v := by
  apply Y.p.basis.ext_elem
  intro j
  rw [WeightBasis.proj_repr, leftCoeff_repr]
  conv_rhs => rw [← hv, rightCoeff_proj, WeightBasis.proj_repr]
  simp [eq_sub_iff_add_eq]

theorem leftCoeff_raise (u : X.Index) (i : I)
    (he : ∀ x, X.p.basis.repr (X.obj.ρ (dp (D) .pos i 1) x) u = 0) (v : (T).obj.V) :
    leftCoeff X Y u ((T).obj.ρ (dp (D) .pos i 1) v) =
      Y.obj.ρ (dp (D) .pos i 1) (leftCoeff X Y u v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change leftCoeff X Y u ((FiniteModuleRep.tensor X.obj Y.obj).ρ _ _) = _
    rw [FiniteModuleRep.tensor_ρ_apply_tmul]
    change leftCoeff X Y u (TensorProduct.map _ _ (specializedCoproduct (D) (dp (D) .pos i 1))) = _
    rw [coproduct_pos, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, dp_zero, leftCoeff_tmul, he]

end DynkinType
end CatLib.WZW
