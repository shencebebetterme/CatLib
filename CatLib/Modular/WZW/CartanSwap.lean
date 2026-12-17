/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:18:42 +08:00
-/
module

public import CatLib.Modular.WZW.CartanConjugation

/-! # Cartan interchange for the two divided coproducts

The Cartan operator followed by the tensor flip carries each torus-adjusted
coproduct term to the corresponding term of the reversed coproduct. This
works with the torus on the right in the source and on the left in the
target. All weights are integral.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)
local notation "D" => t.quantumDatum k
local notation "L" => Fin t.rank → ℤ

theorem opposite_phase (i : Fin t.rank) (r : ℕ) (b : L) :
    t.cartanPhase k (displacement (D) .neg i r) b *
      t.cartanPhase k (displacement (D) .pos i r) b = 1 := by
  rw [← cartanPhase_add_left, show displacement (D) .neg i r + displacement (D) .pos i r = 0 by
    ext j; simp [displacement_pos, displacement_neg], cartanPhase_zero_left]

private theorem phase_pair_pos (i : Fin t.rank) (a b : L) (r s : ℕ) :
    t.cartanPhase k (displacement (D) .neg i r) b *
      t.cartanPhase k (a + displacement (D) .pos i r) (b + displacement (D) .pos i s) =
    t.cartanPhase k a b * t.cartanPhase k (displacement (D) .pos i s) (a + displacement (D) .pos i r) := by
  rw [cartanPhase_add_right, ← mul_assoc, cartanPhase_add_left, mul_left_comm,
    opposite_phase, mul_one, t.cartanPhase_symm k (displacement (D) .pos i s)]

private theorem phase_pair_neg (i : Fin t.rank) (a b : L) (r s : ℕ) :
    t.cartanPhase k (displacement (D) .pos i s) a *
      t.cartanPhase k (a + displacement (D) .neg i r) (b + displacement (D) .neg i s) =
    t.cartanPhase k a b * t.cartanPhase k (displacement (D) .neg i r) (b + displacement (D) .neg i s) := by
  rw [cartanPhase_add_left, ← mul_assoc, cartanPhase_add_right, mul_left_comm,
    t.cartanPhase_symm k a (displacement (D) .neg i s),
    mul_comm (t.cartanPhase k (displacement (D) .pos i s) a), opposite_phase, mul_one]

variable (X Y : t.WeightModules k)
local notation "V" => X.obj.V ⊗[ℂ] Y.obj.V
local notation "W" => Y.obj.V ⊗[ℂ] X.obj.V

/-- The diagonal phase followed by interchange of the two underlying vector spaces. -/
def cartanSwap : V ≃ₗ[ℂ] W :=
  (t.cartanFactor k X.p Y.p).trans (TensorProduct.comm ℂ _ _)

theorem cartanSwap_apply (a : X.Index) (b : Y.Index) :
    t.cartanSwap k X Y (X.p.basis a ⊗ₜ[ℂ] Y.p.basis b) =
      t.cartanPhase k (X.p.degree a) (Y.p.degree b) • (Y.p.basis b ⊗ₜ[ℂ] X.p.basis a) := by
  rw [cartanSwap, LinearEquiv.trans_apply, cartanFactor_apply, map_smul, TensorProduct.comm_tmul]

theorem cartanSwap_divided (i : Fin t.rank) (u : Half) (r s : ℕ) (a : X.Index) (b : Y.Index) :
    t.cartanSwap k X Y
        (X.obj.ρ (dp (D) u i r) (X.p.basis a) ⊗ₜ[ℂ] Y.obj.ρ (dp (D) u i s) (Y.p.basis b)) =
      t.cartanPhase k (X.p.degree a + displacement (D) u i r)
        (Y.p.degree b + displacement (D) u i s) •
        (Y.obj.ρ (dp (D) u i s) (Y.p.basis b) ⊗ₜ[ℂ] X.obj.ρ (dp (D) u i r) (X.p.basis a)) := by
  rw [cartanSwap, LinearEquiv.trans_apply, t.cartanFactor_homogeneous k (X := X) (Y := Y)
    (X.p.shift u i r a) (Y.p.shift u i s b), map_smul, TensorProduct.comm_tmul]

variable (i : Fin t.rank) (r s : ℕ)
local notation "E₀" => dp (D) Half.pos i
local notation "F₀" => dp (D) Half.neg i
local notation "Kp" => specialize (D) (torus (D) i)
local notation "Km" => specialize (D) (torusInv (D) i)

/-- Interchange a term of the raising coproduct. -/
theorem cartanSwap_raise (z : V) :
    t.cartanSwap k X Y (X.obj.tensorAction Y.obj (E₀ r ⊗ₜ[ℂ] (E₀ s * Km^r)) z) =
    Y.obj.tensorAction X.obj (E₀ s ⊗ₜ[ℂ] (Kp^s * E₀ r)) (t.cartanSwap k X Y z) := by
  suffices h : (t.cartanSwap k X Y).toLinearMap ∘ₗ
      X.obj.tensorAction Y.obj (E₀ r ⊗ₜ[ℂ] (E₀ s * Km^r)) =
      Y.obj.tensorAction X.obj (E₀ s ⊗ₜ[ℂ] (Kp^s * E₀ r)) ∘ₗ
        (t.cartanSwap k X Y).toLinearMap from LinearMap.congr_fun h z
  apply (X.p.basis.tensorProduct Y.p.basis).ext
  rintro ⟨a,b⟩
  simp only [Basis.tensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    FiniteModuleRep.tensorAction_tmul, TensorProduct.map_tmul, map_mul, Module.End.mul_apply,
    cartanSwap_apply, map_smul]
  erw [t.signedTorus_action k (Y.p.toral b) .neg i r,
    t.signedTorus_action k (hasWeight_dp (D) (X.p.toral a) .pos i r) .pos i s]
  rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    map_smul, cartanSwap_divided, smul_smul, smul_smul, phase_pair_pos]

/-- Interchange a term of the lowering coproduct. -/
theorem cartanSwap_lower (z : V) :
    t.cartanSwap k X Y (X.obj.tensorAction Y.obj ((F₀ r * Kp^s) ⊗ₜ[ℂ] F₀ s) z) =
    Y.obj.tensorAction X.obj ((Km^r * F₀ s) ⊗ₜ[ℂ] F₀ r) (t.cartanSwap k X Y z) := by
  suffices h : (t.cartanSwap k X Y).toLinearMap ∘ₗ
      X.obj.tensorAction Y.obj ((F₀ r * Kp^s) ⊗ₜ[ℂ] F₀ s) =
      Y.obj.tensorAction X.obj ((Km^r * F₀ s) ⊗ₜ[ℂ] F₀ r) ∘ₗ
        (t.cartanSwap k X Y).toLinearMap from LinearMap.congr_fun h z
  apply (X.p.basis.tensorProduct Y.p.basis).ext
  rintro ⟨a,b⟩
  simp only [Basis.tensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    FiniteModuleRep.tensorAction_tmul, TensorProduct.map_tmul, map_mul, Module.End.mul_apply,
    cartanSwap_apply, map_smul]
  erw [t.signedTorus_action k (X.p.toral a) .pos i s,
    t.signedTorus_action k (hasWeight_dp (D) (Y.p.toral b) .neg i s) .neg i r]
  rw [map_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    map_smul, cartanSwap_divided, smul_smul, smul_smul, phase_pair_neg]

end CatLib.WZW.DynkinType
