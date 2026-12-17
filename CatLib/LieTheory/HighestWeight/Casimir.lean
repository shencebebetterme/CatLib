/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:48:27 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Casimir
public import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Ring

/-! # Casimir operators on highest weight vectors -/

@[expose] public section

namespace CatLib.LieTheory

open Module LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- Evaluate the Casimir in a basis consisting of Cartan vectors and normalized
pairs of opposite root vectors. On a highest vector the reversed root products
vanish, and each surviving root product acts through the bracket of its factors. -/
theorem casimirOfBasis_act_highest {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype R] [DecidableEq R] (B : LinearMap.BilinForm K L) (hn : B.Nondegenerate)
    (b : Basis (ι ⊕ (R ⊕ R)) K L) (v : V) (a a' : ι → K) (t : R → K)
    (hCartan : ∀ i, ⁅b (.inl i), v⁆ = a i • v)
    (hDualCartan : ∀ i, ⁅B.dualBasis hn b (.inl i), v⁆ = a' i • v)
    (hDualPos : ∀ i, B.dualBasis hn b (.inr (.inl i)) = b (.inr (.inr i)))
    (hDualNeg : ∀ i, B.dualBasis hn b (.inr (.inr i)) = b (.inr (.inl i)))
    (hTop : ∀ i, ⁅b (.inr (.inl i)), v⁆ = 0)
    (hBracket : ∀ i, ⁅⁅b (.inr (.inl i)), b (.inr (.inr i))⁆, v⁆ = t i • v) :
    UniversalEnvelopingAlgebra.lift K (toEnd K L V) (casimirOfBasis B hn b) v =
      ((∑ i, a i * a' i) + ∑ i, t i) • v := by
  have cartan (i : ι) : ⁅b (.inl i), ⁅B.dualBasis hn b (.inl i), v⁆⁆ = (a i * a' i) • v := by
    rw [hDualCartan, lie_smul, hCartan, smul_smul, mul_comm]
  have pos (i : R) : ⁅b (.inr (.inl i)), ⁅B.dualBasis hn b (.inr (.inl i)), v⁆⁆ = t i • v := by
    rw [hDualPos, leibniz_lie, hBracket, hTop, lie_zero, add_zero]
  have neg (i : R) : ⁅b (.inr (.inr i)), ⁅B.dualBasis hn b (.inr (.inr i)), v⁆⁆ = 0 := by
    rw [hDualNeg, hTop, lie_zero]
  simp only [casimirOfBasis, map_add, map_sum, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
    Fintype.sum_sum_type, cartan, pos, neg, Finset.sum_const_zero, add_zero, add_smul,
    Finset.sum_smul]

/-- For the normalized rank-one Casimir `ef + fe + h²/2`, a highest vector
of weight `μ` has eigenvalue `μ(μ+2)/2`. -/
theorem slTwo_casimir_act_highest [CharZero K] {h e f : L} (s : IsSl2Triple h e f)
    {v : V} {μ : K} (hv : s.HasPrimitiveVectorWith v μ) :
    ⁅e, ⁅f, v⁆⁆ + ⁅f, ⁅e, v⁆⁆ + (2 : K)⁻¹ • ⁅h, ⁅h, v⁆⁆ = (μ * (μ + 2) / 2) • v := by
  rw [leibniz_lie, s.lie_e_f, hv.lie_h, hv.lie_e, lie_zero, add_zero, add_zero,
    lie_smul, hv.lie_h, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

end CatLib.LieTheory
