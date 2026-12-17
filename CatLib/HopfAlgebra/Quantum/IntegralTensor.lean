/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:50:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ToralCoproduct
public import CatLib.HopfAlgebra.Quantum.IntegralDual

/-! # Tensor products of modules with prescribed toral binomials

Normalize in each slot separately. Every summand of the coproduct
in positive order vanishes on at least one of the two factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  {X Y : WeightModule D} {a b : ι → ℤ} {x : X.obj.V} {y : Y.obj.V}

theorem IntegralWeight.tensor (hx : X.IntegralWeight a x) (hy : Y.IntegralWeight b y) :
    (X.tensor Y).IntegralWeight (a+b) (x ⊗ₜ[k] y) := by
  refine ⟨X.proj_tmul Y hx.proj hy.proj, ?_⟩
  intro i t
  change (FiniteModuleRep.tensor X.obj Y.obj).ρ _ (x ⊗ₜ[k] y) = 0
  rw [FiniteModuleRep.tensor_ρ_apply_tmul, Pi.add_apply, neg_add]
  change TensorProduct.map _ _ (specializedCoproduct D
    (toralBinomial D i (-a i + -b i) (t+1))) = 0
  rw [coproduct_toralBinomial, map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨r,s⟩ h
  have e : r+s = t+1 := Finset.mem_antidiagonal.mp h
  rw [TensorProduct.map_tmul, FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply, map_mul,
    map_mul, Module.End.mul_apply, Module.End.mul_apply]
  cases r with
  | zero =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    rw [hy.normalized, map_zero, tmul_zero]
  | succ r => rw [hx.normalized, map_zero, zero_tmul]

theorem HasIntegralWeights.tensor (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights) :
    (X.tensor Y).HasIntegralWeights := by
  apply HasIntegralWeights.of_basis
  rintro ⟨j,l⟩ i t
  erw [Module.Basis.tensorProduct_apply X.p.basis Y.p.basis]
  exact ((hX.basis j).tensor (hY.basis l)).normalized i t

end CatLib.QuantumGroup.Lusztig.WeightModule
