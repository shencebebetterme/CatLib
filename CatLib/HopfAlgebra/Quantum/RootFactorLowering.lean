/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:13:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningTorus
public import CatLib.HopfAlgebra.Quantum.RootFactorAlgebra

/-! # The simple-root factor and the lowering coproduct

The Cartan term in the straightening of `Eᵢ⁽ⁿ⁺¹⁾ Fᵢ` cancels the
difference of the two toral terms at order `n`. The proof takes place
in the specialized algebra without division by quantum factorials.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open LaurentPolynomial (T)
open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "K₀" => specialize D (torus D i)
local notation "Ki" => specialize D (torusInv D i)
local notation "E₀" => dp D Half.pos i
local notation "F₀" => dp D Half.neg i

private theorem denominator (φ : Coeff →+* k) (q : kˣ)
    (h : ∀ a, φ (T a) = weight q a) (d : ℕ) :
    φ (T d - T (-(d : ℤ))) = ((q ^ d : kˣ) : k) - ((q ^ d : kˣ) : k)⁻¹ := by
  rw [map_sub, h, h, weight_eq, weight_eq, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val]

theorem toralBinomial_one (c : ℤ) :
    toralBinomial D i c 1 = factor D i c := by
  have e : (T (D.d i) - T (-(D.d i : ℤ)) : Coeff) • integralBinomial D i c 1 =
      (T (D.d i * c) : Coeff) • torus D i - (T (D.d i * -c) : Coeff) • torusInv D i := by
    apply Subtype.ext
    simp only [Subalgebra.coe_smul, Subalgebra.coe_sub,
      ← IsScalarTower.algebraMap_smul Frac (R := Coeff), denominator _ _ generic_weight,
      map_local_weight _ _ generic_weight]
    change _ • genericBinomial D i c 1 = _
    rw [genericBinomial, Nat.cast_one, quantumInteger_one, inv_one, one_smul,
      genericBinomial_zero, mul_one, Nat.cast_zero, sub_zero, cartanFactor, smul_smul,
      Datum.coeff, show (generic D).param i = v ^ D.d i by rfl,
      mul_inv_cancel₀ (sub_ne_zero.mpr (v_pow_ne_inv (D.pos i))), one_smul]
    rfl
  have he := congrArg (specialize D) e
  simp only [specialize_smul, denominator _ _ (eval_weight _), map_sub (specialize D),
    map_local_weight _ _ (eval_weight _)] at he
  exact (inv_smul_eq_iff₀ (sub_ne_zero.mpr (D.admissible i))).mpr he.symm |>.symm

theorem dp_pos_mul_neg_one (n : ℕ) :
    E₀ (n+1) * F₀ 1 = F₀ 1 * E₀ (n+1) + factor D i (-n) * E₀ n := by
  rw [dp_straightening, min_eq_right (show 1 ≤ n+1 by omega), Finset.sum_range_succ,
    Finset.sum_range_one, toralBinomial_zero, mul_one, Nat.sub_zero, Nat.sub_zero, Nat.sub_self,
    dp_zero, one_mul, Nat.succ_sub_one, show 2*((1 : ℕ) : ℤ)-(n+1 : ℕ)-(1 : ℕ) = -n by omega,
    toralBinomial_one]

private theorem weighted_commutator (n : ℕ) :
    ((D.param i : k)^n * ((D.param i : k) - (D.param i : k)⁻¹)) •
      (E₀ (n+1) * F₀ 1 - F₀ 1 * E₀ (n+1)) = K₀ * E₀ n - E₀ n * Ki := by
  have h : (D.param i : k) - (D.param i : k)⁻¹ ≠ 0 := sub_ne_zero.mpr (D.admissible i)
  rw [dp_pos_mul_neg_one, add_sub_cancel_left, factor, smul_mul_assoc, smul_smul,
    Datum.coeff, mul_assoc, mul_inv_cancel₀ h, mul_one, ← smul_mul_assoc,
    smul_sub, ← zpow_natCast, ← weight_eq, smul_smul, smul_smul, ← weight_add,
    ← weight_add, add_neg_cancel, neg_neg, weight_zero, one_smul, sub_mul, smul_mul_assoc,
    dp_torusInv, displacement, D.diag, mul_two]

theorem lowering_step (n : ℕ) :
    term D i n * (Ki ⊗ₜ[k] F₀ 1) - (K₀ ⊗ₜ[k] F₀ 1) * term D i n =
      (F₀ 1 ⊗ₜ[k] (1 : Specialized D)) * term D i (n+1) -
        term D i (n+1) * (F₀ 1 ⊗ₜ[k] (1 : Specialized D)) := by
  rw [← neg_inj, neg_sub, neg_sub]
  simp only [term, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, dp_one_mul D i .neg, dp_mul_one D i .neg, ← smul_sub, ← sub_tmul]
  rw [tmul_smul, ← weighted_commutator]
  simp only [smul_tmul', smul_smul, coefficient_succ, mul_assoc]

/-- At a vanishing coefficient the truncated factor intertwines the two lowering
coproducts with their indicated toral twists. -/
theorem partialSum_lowering (m : ℕ) (hm : WeightModule.RootSeries.coefficient D i m = 0) :
    partialSum D i m * (F₀ 1 ⊗ₜ[k] (1 : Specialized D) + Ki ⊗ₜ[k] F₀ 1) =
      (F₀ 1 ⊗ₜ[k] (1 : Specialized D) + K₀ ⊗ₜ[k] F₀ 1) * partialSum D i m := by
  rw [add_comm, add_comm (F₀ 1 ⊗ₜ[k] (1 : Specialized D))]
  exact telescope D i _ _ _ (lowering_step D i) m hm

end CatLib.QuantumGroup.Lusztig.RootFactor
