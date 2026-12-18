/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:55:08 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Schur
public import CatLib.FusionRing.ComplexBasedRing

/-! # Extension of scalars for formal codegrees -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module TensorProduct BasedRingData
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
local notation "R" => ℂ ⊗[ℤ] A
local notation "b" => B.basis.baseChange ℂ

variable (σ : ℂ ≃+* ℂ)

def act : (R) ≃+* (R) :=
  (Algebra.TensorProduct.congr σ.toIntAlgEquiv (AlgEquiv.refl : A ≃ₐ[ℤ] A)).toRingEquiv

theorem act_tmul (x : ℂ) (y : A) : act σ (x ⊗ₜ[ℤ] y) = σ x ⊗ₜ[ℤ] y := rfl

theorem act_smul (c : ℂ) (x : R) : act σ (c • x) = σ c • act σ x := by
  induction x using TensorProduct.inductionOn with
  | add a y ha hb => simp [smul_add,ha,hb]
  | tmul a y => rw [smul_tmul',smul_eq_mul,act_tmul,act_tmul,map_mul,smul_tmul',smul_eq_mul]

omit [Fintype I] in
theorem act_trace (x : R) : B.complexTrace (act σ x) = σ (B.complexTrace x) := by
  induction x using TensorProduct.inductionOn with
  | add a y ha hb => simp [ha,hb]
  | tmul a y => rw [act_tmul,B.complexTrace_tmul,B.complexTrace_tmul,map_mul,map_intCast]

omit [Fintype I] in
theorem unit_trace (hu : B.IsUnital) : B.complexTrace 1 = 1 := by
  obtain ⟨u,hu⟩ := hu
  change B.complexTrace ((1:ℂ) ⊗ₜ[ℤ] (1:A)) = _
  rw [B.complexTrace_tmul,← hu,B.tau_basis]
  simp [hu ▸ B.basis.repr_self u]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : A →+* End ℂ V)

def extend : (R) →ₐ[ℂ] End ℂ V := AlgHom.liftEquiv ℤ ℂ A (End ℂ V) ρ.toIntAlgHom

omit [Fintype I] [FiniteDimensional ℂ V] in
theorem extend_basis (i : I) : extend ρ (b i) = ρ (B.basis i) := by
  simp [extend,Module.Basis.baseChange_apply]

def schur : R := ∑ i, LinearMap.trace ℂ V (ρ (B.basis (B.dual i))) • b i

omit [FiniteDimensional ℂ V] in
theorem schur_pair (x : R) :
    B.complexTrace (schur B ρ * x) = LinearMap.trace ℂ V (extend ρ x) := by
  have base (i : I) : B.complexTrace (schur B ρ * b i) =
      LinearMap.trace ℂ V (extend ρ (b i)) := by
    rw [extend_basis,schur,Finset.sum_mul]
    simp only [smul_mul_assoc,map_sum,map_smul,B.complexTrace_mul_basis,smul_eq_mul]
    simp [B.dual_involutive i]
  rw [← (b).sum_repr x,Finset.mul_sum]
  simp only [mul_smul_comm,map_sum,map_smul,base]

def formal : ℂ :=
  (∑ i, LinearMap.trace ℂ V (ρ (B.basis (B.dual i))) *
    LinearMap.trace ℂ V (ρ (B.basis i))) / (finrank ℂ V : ℂ)

theorem support [Nontrivial V]
    (irr : ∀ U : Submodule ℂ V, (∀ i v, v ∈ U → ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤) :
    formal B ρ ≠ 0 ∧ ∃ p : R, Block p ∧ B.complexTrace p = (finrank ℂ V : ℂ) / formal B ρ ∧
      (LinearBlock p ↔ finrank ℂ V = 1) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  apply character_block (extend ρ) B.complexTrace_positive (schur_pair B ρ)
  · intro U h
    exact irr U fun i v hv => by rw [← extend_basis B ρ]; exact h _ v hv
  · rw [formal,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne'),schur]
    simp only [map_sum,map_smul,extend_basis,smul_eq_mul]

end CatLib.Codegree
