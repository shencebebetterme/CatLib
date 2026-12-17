/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:52:21 +08:00
-/
module

public import CatLib.Modular.WZW.CartanNaturality
public import CatLib.HopfAlgebra.Quantum.WeightDual

/-! # Cartan conjugation of divided powers

Conjugation by the diagonal factor introduces a torus power on the other
tensor factor. These identities include divided powers of orders for
which the quantum factorial vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)
local notation "L" => Fin t.rank → ℤ
local notation "D" => t.quantumDatum k

@[simp] theorem cartanPhase_zero_left (a : L) : t.cartanPhase k 0 a = 1 := by
  apply mul_left_cancel₀ (t.cartanPhase_ne_zero k 0 a)
  rw [← t.cartanPhase_add_left, zero_add, mul_one]

@[simp] theorem cartanPhase_zero_right (a : L) : t.cartanPhase k a 0 = 1 := by
  rw [cartanPhase_symm, cartanPhase_zero_left]

/-- The phase of a positive or negative multiple of a simple root. -/
theorem cartanPhase_displacement (s : Half) (l : Fin t.rank) (n : ℕ) (a : L) :
    t.cartanPhase k (displacement (D) s l n) a =
      weight ((D).param l) (match s with | .pos => a l | .neg => -a l) ^ n := by
  have e : t.cartanPhase k (displacement (D) s l 1) a =
      weight ((D).param l) (match s with | .pos => a l | .neg => -a l) := by
    cases s
    · rw [show displacement (D) .pos l 1 = t.cartan l by
        ext j; simp [displacement_pos]]
      exact t.cartanPhase_simple k l a
    · apply mul_left_cancel₀ (t.cartanPhase_ne_zero k (t.cartan l) a)
      rw [← cartanPhase_add_left, show t.cartan l + displacement (D) .neg l 1 = 0 by
        ext j; simp [displacement_neg], cartanPhase_zero_left, cartanPhase_simple,
        ← weight_add, add_neg_cancel, weight_zero]
  induction n with
  | zero =>
    rw [show displacement (D) s l 0 = 0 by ext; simp [displacement],
      cartanPhase_zero_left, pow_zero]
  | succ n ih =>
    rw [show displacement (D) s l (n+1) = displacement (D) s l n + displacement (D) s l 1 by
      ext j; simp [displacement, add_mul], cartanPhase_add_left, ih, e, pow_succ]

/-- The torus element contributed by a simple raising or lowering operator. -/
def signedTorus (s : Half) (l : Fin t.rank) : t.restricted k :=
  specialize (D) (match s with | .pos => torus (D) l | .neg => torusInv (D) l)

theorem signedTorus_action {X : t.Representations k} {a : L} {x : X.V}
    (h : HasWeight (D) X a x) (s : Half) (l : Fin t.rank) (n : ℕ) :
    X.ρ (t.signedTorus k s l ^ n) x =
      t.cartanPhase k (displacement (D) s l n) a • x := by
  rw [cartanPhase_displacement]
  cases s
  · exact eigen_pow _ (h l) n
  · exact eigen_pow _ (h.torusInv_apply l) n

variable (X Y : t.WeightModules k)

/-- Conjugation of a divided power acting on the first tensor factor. -/
theorem cartanFactor_conj_left (s : Half) (l : Fin t.rank) (n : ℕ) :
    (t.cartanFactor k X.p Y.p).toLinearMap ∘ₗ
      TensorProduct.map (X.obj.ρ (dp (D) s l n)) (LinearMap.id : Module.End ℂ Y.obj.V) =
    TensorProduct.map (X.obj.ρ (dp (D) s l n)) (Y.obj.ρ (t.signedTorus k s l ^ n)) ∘ₗ
      (t.cartanFactor k X.p Y.p).toLinearMap := by
  apply (X.p.basis.tensorProduct Y.p.basis).ext
  rintro ⟨i,j⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.tensorProduct_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, cartanFactor_apply, map_smul]
  rw [t.cartanFactor_dp_left k (X := X) (Y := Y), cartanPhase_add_left,
    t.signedTorus_action k (Y.p.toral j), TensorProduct.tmul_smul, smul_smul]

/-- Conjugation of a divided power acting on the second tensor factor. -/
theorem cartanFactor_conj_right (s : Half) (l : Fin t.rank) (n : ℕ) :
    (t.cartanFactor k X.p Y.p).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.id : Module.End ℂ X.obj.V) (Y.obj.ρ (dp (D) s l n)) =
    TensorProduct.map (X.obj.ρ (t.signedTorus k s l ^ n)) (Y.obj.ρ (dp (D) s l n)) ∘ₗ
      (t.cartanFactor k X.p Y.p).toLinearMap := by
  apply (X.p.basis.tensorProduct Y.p.basis).ext
  rintro ⟨i,j⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.tensorProduct_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, cartanFactor_apply, map_smul]
  rw [t.cartanFactor_dp_right k (X := X) (Y := Y), cartanPhase_add_right,
    t.signedTorus_action k (X.p.toral i), ← TensorProduct.smul_tmul', smul_smul,
    t.cartanPhase_symm k (displacement (D) s l n)]

end CatLib.WZW.DynkinType
