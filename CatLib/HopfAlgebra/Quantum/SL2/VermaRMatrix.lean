/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, BraidRep/Homological/GenericVerma.
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.VermaBraiding
public import CatLib.HopfAlgebra.Quantum.SerreCoefficients

/-! # The normalized universal R-matrix on Verma modules

The triangular recurrence for the braiding is exactly the quantum exponential
of E ⊗ F, followed by the normalized Cartan factor and the flip.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace CatLib.QuantumSL2.Verma

open QuantumSL2Generator QuantumGroup YangBaxter

variable {k : Type*} [Field k] (q s : kˣ)
local notation "V" => (ℕ →₀ k)
local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)

def expCoefficient (m : ℕ) : k := Q ^ m.choose 2 * d ^ m / quantumFactorial q m

theorem expCoefficient_succ (m : ℕ) :
    expCoefficient q (m+1) =
      Q^m * d^2 / (((q ^ ((m : ℤ)+1) : kˣ) : k) - ((q ^ (-((m : ℤ)+1)) : kˣ) : k)) *
        expCoefficient q m := by
  unfold expCoefficient
  rw [quantumFactorial_succ,Nat.choose_succ_succ m 1,Nat.choose_one_right,pow_add,pow_succ d]
  simp only [quantumInteger, Nat.cast_add, Nat.cast_one, Units.val_zpow_eq_zpow_val,
    div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The nilpotent part of the R-matrix, a finite series on each pure basis tensor. -/
def quasiR : Module.End k (V ⊗[k] V) :=
  ((vermaBasis k).tensorProduct (vermaBasis k)).constr k fun p =>
    ∑ m ∈ Finset.range (p.1+1), expCoefficient q m •
      (((rep q s (gen q E))^m) (v k p.1) ⊗ₜ[k] ((rep q s (gen q F))^m) (v k p.2))

/-- The diagonal Cartan part divided by its value on the highest tensor. -/
def cartanFactor : Module.End k (V ⊗[k] V) :=
  ((vermaBasis k).tensorProduct (vermaBasis k)).constr k fun p =>
    (S⁻¹ ^ (p.1+p.2) * Q ^ (2*p.1*p.2)) • (v k p.1 ⊗ₜ[k] v k p.2)

theorem cartanFactor_v (a c : ℕ) :
    cartanFactor q s (v k a ⊗ₜ[k] v k c) =
      (S⁻¹ ^ (a+c) * Q ^ (2*a*c)) • (v k a ⊗ₜ[k] v k c) := by
  unfold cartanFactor
  rw [← vermaBasis_apply,← vermaBasis_apply c,
    ← Module.Basis.tensorProduct_apply (vermaBasis k) (vermaBasis k) a c,
    Module.Basis.constr_basis]
  rw [Module.Basis.tensorProduct_apply,vermaBasis_apply,vermaBasis_apply]

variable {q} (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
include hq

theorem expCoefficient_tmul (a c m : ℕ) :
    expCoefficient q m •
      (((rep q s (gen q E))^m) (v k a) ⊗ₜ[k] ((rep q s (gen q F))^m) (v k c)) =
      gamma q s a m • (v k (a-m) ⊗ₜ[k] v k (c+m)) := by
  induction m with
  | zero => simp [expCoefficient]
  | succ m ih =>
    have hd : d ≠ 0 := by simpa using zpow_sub_zpow_neg_ne_zero hq 0
    have h := congrArg (TensorProduct.map (rep q s (gen q E)) (rep q s (gen q F))) ih
    simp only [map_smul, TensorProduct.map_tmul, ← Module.End.mul_apply, ← pow_succ'] at h
    rw [expCoefficient_succ, mul_smul, h,rep_gen,rep_gen,generator_E,generator_F,
      ← TensorProduct.smul_tmul',smul_smul,smul_smul,raiseCoeff_eq_raiseScalar,
      Nat.sub_sub,← Nat.add_assoc,gamma]
    congr 1
    simp only [div_eq_mul_inv]
    generalize d = u at hd ⊢
    field_simp

theorem quasiR_v (a c : ℕ) :
    quasiR q s (v k a ⊗ₜ[k] v k c) = ∑ m ∈ Finset.range (a + 1),
      gamma q s a m • (v k (a-m) ⊗ₜ[k] v k (c+m)) := by
  unfold quasiR
  rw [← vermaBasis_apply,← vermaBasis_apply c,
    ← Module.Basis.tensorProduct_apply (vermaBasis k) (vermaBasis k) a c,
    Module.Basis.constr_basis]
  exact Finset.sum_congr rfl (fun m _ => expCoefficient_tmul s hq a c m)

/-- Identification with the normalized universal R-matrix, in every degree. -/
theorem braiding_eq_flip_R :
    braiding q s = (TensorProduct.comm k V V).toLinearMap ∘ₗ
      cartanFactor q s ∘ₗ quasiR q s := by
  refine ((vermaBasis k).tensorProduct (vermaBasis k)).ext fun ⟨a,c⟩ => ?_
  rw [Module.Basis.tensorProduct_apply,vermaBasis_apply,vermaBasis_apply,braiding_v]
  simp only [LinearMap.comp_apply,quasiR_v s hq,map_sum,map_smul,cartanFactor_v,
    LinearEquiv.coe_coe,TensorProduct.comm_tmul,smul_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := Finset.mem_range.mp hm
  rw [show a-m+(c+m) = a+c by omega,Units.val_inv_eq_inv_val,mul_comm]

omit hq in
@[simp] theorem braiding_highest :
    braiding q s (v k 0 ⊗ₜ[k] v k 0) = v k 0 ⊗ₜ[k] v k 0 := by
  simp [braiding_v]

end CatLib.QuantumSL2.Verma
end
