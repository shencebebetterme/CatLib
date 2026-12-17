/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:06:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Bialgebra
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Antipode of quantum sl₂ (EGNO 5.6.2)

We check the defining relations in the opposite algebra and then
check both convolution identities on the generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator
variable {k : Type*} [Field k] (q : kˣ)
local notation "U" => QuantumSL2 q
local notation "e" => gen q E
local notation "f" => gen q F
local notation "t" => gen q K
local notation "s" => gen q Kinv
local notation "d" => ((q : k) - (q : k)⁻¹)⁻¹

set_option backward.isDefEq.respectTransparency false

theorem conjugate_FE : t * f * (e * s) = f * e := by
  calc
    _ = (t * f * s) * (t * e * s) := by
      simp only [mul_assoc, ← mul_assoc s t, Kinv_mul_K, one_mul]
    _ = _ := by
      rw [conjugate_E, conjugate_F, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← mul_pow, inv_mul_cancel₀ q.ne_zero, one_pow, one_smul]

/-- The values of S before passing to the opposite algebra. -/
def antipodeValue : QuantumSL2Generator → U
  | E => -(e * s)
  | F => -(t * f)
  | K => s
  | Kinv => t

def antiGen (i : QuantumSL2Generator) : Uᵐᵒᵖ := MulOpposite.op (antipodeValue q i)

theorem anti_relations : Relations q (antiGen q) := by
  constructor <;> apply MulOpposite.unop_injective <;>
    simp only [antiGen, antipodeValue, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_smul, MulOpposite.unop_sub, MulOpposite.unop_one]
  · exact K_mul_Kinv q
  · exact Kinv_mul_K q
  · change t * (-(e * s) * s) = (q : k) ^ 2 • -(e * s)
    rw [neg_mul (e * s) s, mul_neg t _]
    rw [← mul_assoc, ← mul_assoc, conjugate_E, smul_mul_assoc, smul_neg]
  · change t * (-(t * f) * s) = (q : k)⁻¹ ^ 2 • -(t * f)
    rw [neg_mul (t * f) s, mul_neg t _]
    rw [conjugate_F, mul_smul_comm, smul_neg]
  · change -(t * f) * -(e * s) - -(e * s) * -(t * f) = d • (s - t)
    rw [neg_mul_neg (t * f) (e * s), neg_mul_neg (e * s) (t * f)]
    rw [conjugate_FE, mul_assoc e, ← mul_assoc s t,
      Kinv_mul_K, one_mul, ← neg_sub, commutator, ← smul_neg d (t - s), neg_sub]

/-- The antihomomorphism defined on the quotient. -/
def antiHom : U →ₐ[k] Uᵐᵒᵖ := lift q (antiGen q) (anti_relations q)

@[simp] theorem antiHom_gen (i : QuantumSL2Generator) :
    antiHom q (gen q i) = MulOpposite.op (antipodeValue q i) := lift_gen _ _ _ _

instance hopfAlgebra : HopfAlgebra k U := by
  refine HopfAlgebra.ofAntipodeOfAdjoin (antiHom q) (adjoin_range_gen q) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    cases i <;> simp only [comul_gen, counit_gen, delta, epsilon, map_add,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, antiHom_gen, Algebra.linearMap_apply, map_one, map_zero, antipodeValue]
    · change -(e * s) * t + 1 * e = 0
      rw [neg_mul (e * s) t]
      rw [mul_assoc, Kinv_mul_K, mul_one, one_mul, neg_add_cancel]
    · change -(t * f) * 1 + t * f = 0
      rw [mul_one, neg_add_cancel]
    · exact Kinv_mul_K q
    · exact K_mul_Kinv q
  · rintro _ ⟨i, rfl⟩
    cases i <;> simp only [comul_gen, counit_gen, delta, epsilon, map_add,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, antiHom_gen, Algebra.linearMap_apply, map_one, map_zero, antipodeValue]
    · change e * s + 1 * -(e * s) = 0
      rw [one_mul, add_neg_cancel]
    · change f * 1 + s * -(t * f) = 0
      rw [mul_neg s (t * f)]
      rw [mul_one, ← mul_assoc, Kinv_mul_K, one_mul, add_neg_cancel]
    · exact K_mul_Kinv q
    · exact Kinv_mul_K q

@[simp] theorem antipode_gen (i : QuantumSL2Generator) :
    HopfAlgebra.antipode k (gen q i) = antipodeValue q i :=
  congrArg MulOpposite.unop (antiHom_gen q i)

end CatLib.QuantumSL2
