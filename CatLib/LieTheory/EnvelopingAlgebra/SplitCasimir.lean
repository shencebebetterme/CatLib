/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:41:13 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Casimir
public import CatLib.HopfAlgebra.Enveloping
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # The split Casimir and the diagonal action (BK 1.4.1)

Invariance makes the split tensor commute with the diagonal Lie action.
Symmetry gives the factor of two in the coproduct formula. These are
separate hypotheses, and the tensor identities hold in any characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory

open Module TensorProduct TensorLeg Coalgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
  (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (b : Basis ι K L)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "u" => UniversalEnvelopingAlgebra.ι K (L := L)
local notation "d" => B.dualBasis hB b
local notation "Δ" => Coalgebra.comul (R := K)

/-- The two legs of the Casimir before multiplying in the enveloping algebra. -/
def splitCasimir : U ⊗[K] U := ∑ i, u (b i) ⊗ₜ[K] u (d i)

local notation "Ω" => splitCasimir B hB b
local notation "Q" => casimirOfBasis B hB b

/-- The split Casimir depends only on the nondegenerate form. -/
theorem splitCasimir_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Basis κ K L) :
    Ω = splitCasimir B hB c :=
  dualBasis_contraction_eq B hB b c ((TensorProduct.mk K U U).compl₁₂ (u).toLinearMap (u).toLinearMap)

/-- Every Lie generator acts diagonally on the two factors and commutes with Ω. -/
theorem splitCasimir_commute (hInv : B.lieInvariant L) (x : L) : Commute (Δ (u x)) Ω := by
  let F := (TensorProduct.mk K U U).compl₁₂ (u).toLinearMap (u).toLinearMap
  have deriv (y z : L) : ⁅Δ (u x), u y ⊗ₜ[K] u z⁆ = F ⁅x, y⁆ z + F y ⁅x, z⁆ := by
    change _ = u ⁅x, y⁆ ⊗ₜ[K] u z + u y ⊗ₜ[K] u ⁅x, z⁆
    rw [(u).map_lie, (u).map_lie]
    simp only [Ring.lie_def, UniversalEnvelopingAlgebra.comul_ι, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]
    abel
  change Δ (u x) * Ω = Ω * Δ (u x)
  apply sub_eq_zero.mp
  change ⁅Δ (u x), Ω⁆ = 0
  simp only [splitCasimir, lie_sum, deriv, Finset.sum_add_distrib]
  have e : (∑ i, F (b i) ⁅x, d i⁆) = -∑ i, F ⁅x, b i⁆ (d i) :=
    dualBasis_contraction_skew B hB b F (LieAlgebra.ad K L x) (hInv x)
  rw [e, add_neg_cancel]

/-- The last leg of Ω is primitive, giving Ω₁₂ + Ω₁₃ on three factors. -/
theorem splitCasimir_deltaLast :
    deltaLast (Bialgebra.comulAlgHom K U) Ω = firstTwo Ω + outerTwo Ω := by
  simp only [splitCasimir, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change u (b i) ⊗ₜ[K] Δ (u (d i)) =
    u (b i) ⊗ₜ[K] (u (d i) ⊗ₜ[K] 1) + u (b i) ⊗ₜ[K] (1 ⊗ₜ[K] u (d i))
  rw [UniversalEnvelopingAlgebra.comul_ι, tmul_add, add_comm]

/-- The infinitesimal braid relation used to cancel the three-point
terms of the KZ curvature (BK 1.4.7). -/
theorem splitCasimir_infinitesimal_braid (hInv : B.lieInvariant L) :
    Commute (firstTwo Ω + outerTwo Ω) (lastTwo Ω) := by
  rw [← splitCasimir_deltaLast]
  change _ * _ = _ * _
  conv_lhs => lhs; unfold splitCasimir
  conv_rhs => rhs; unfold splitCasimir
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (u (b i) ⊗ₜ[K] Δ (u (d i))) * (1 ⊗ₜ[K] Ω) =
    (1 ⊗ₜ[K] Ω) * (u (b i) ⊗ₜ[K] Δ (u (d i)))
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, (splitCasimir_commute B hB b hInv (d i)).eq]

/-- The cross terms in the coproduct of the quadratic Casimir coincide for
a symmetric form. -/
theorem comul_casimirOfBasis (h : B.IsSymm) :
    Δ Q = Q ⊗ₜ[K] 1 + 1 ⊗ₜ[K] Q + (Ω + Ω) := by
  have e := splitCasimir_eq B hB b d
  unfold splitCasimir at e
  rw [B.dualBasis_dualBasis hB h] at e
  simp only [casimirOfBasis, map_sum, Bialgebra.comul_mul, UniversalEnvelopingAlgebra.comul_ι,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    Finset.sum_add_distrib, sum_tmul, tmul_sum, splitCasimir, ← e]
  abel

/-- On a common eigenvector of the tensor and factor Casimirs, Ω acts
by half the difference of the three eigenvalues. -/
theorem splitCasimir_eigenvalue (h : B.IsSymm) [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] (ρ : U ⊗[K] U →ₗ[K] End K V)
    (v : V) (a b' c : K) (ha : ρ (Q ⊗ₜ[K] 1) v = a • v)
    (hb : ρ (1 ⊗ₜ[K] Q) v = b' • v) (hc : ρ (Δ Q) v = c • v) :
    ρ Ω v = ((c - a - b') / 2) • v := by
  rw [comul_casimirOfBasis B hB b h] at hc
  simp only [map_add, LinearMap.add_apply, ha, hb] at hc
  apply (smul_right_injective V (NeZero.ne (2 : K)))
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ (NeZero.ne (2 : K)), two_smul, sub_smul, sub_smul, ← hc]
  abel

end CatLib.LieTheory
