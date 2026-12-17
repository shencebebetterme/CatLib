/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:59:21 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.Casimir
public import Mathlib.Algebra.Lie.InvariantForm

/-! # The Casimir scalar and the Weyl shift -/

@[expose] public section

namespace CatLib.LieTheory

open Module LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
omit [CharZero K] in
/-- The bracket of opposite normalized root vectors represents the root under the invariant form. -/
theorem invariantForm_pair_opposite {B : LinearMap.BilinForm K L} (hinv : B.lieInvariant L)
    {h e f : L} {a : K} (he : ⁅h,e⁆ = a • e) (hp : B e f = 1) :
    B h ⁅e,f⁆ = a := by
  have q := hinv e h f
  rw [← lie_skew e h, he, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, hp, smul_eq_mul, mul_one] at q
  exact (neg_inj.mp q).symm
/-- Contraction with the dual Cartan basis gives the squared weight. The opposite-root brackets give twice the Weyl vector. -/
theorem casimirOfBasis_act_shiftedNorm {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype R] [DecidableEq R] (B : LinearMap.BilinForm K L) (hn : B.Nondegenerate)
    (b : Basis (ι ⊕ (R ⊕ R)) K L) (u : L) (v : V)
    (hposDual : ∀ i, B.dualBasis hn b (.inr (.inl i)) = b (.inr (.inr i)))
    (hnegDual : ∀ i, B.dualBasis hn b (.inr (.inr i)) = b (.inr (.inl i)))
    (orthPos : ∀ i, B u (b (.inr (.inl i))) = 0)
    (orthNeg : ∀ i, B u (b (.inr (.inr i))) = 0)
    (hv : ∀ i, ⁅b (.inl i), v⁆ = B u (b (.inl i)) • v)
    (hvd : ∀ i, ⁅B.dualBasis hn b (.inl i), v⁆ = B u (B.dualBasis hn b (.inl i)) • v)
    (hTop : ∀ i, ⁅b (.inr (.inl i)), v⁆ = 0)
    (hBracket : ∀ i, ⁅⁅b (.inr (.inl i)), b (.inr (.inr i))⁆, v⁆ =
      B u ⁅b (.inr (.inl i)), b (.inr (.inr i))⁆ • v) :
    let ρ := (2 : K)⁻¹ • ∑ i : R, ⁅b (.inr (.inl i)), b (.inr (.inr i))⁆
    UniversalEnvelopingAlgebra.lift K (toEnd K L V) (casimirOfBasis B hn b) v =
      B u (u + (2 : K) • ρ) • v := by
  let d := B.dualBasis hn b
  have hu := congrArg (B u) (d.sum_repr u)
  change B u (∑ i, (d.repr u i) • d i) = B u u at hu
  rw [map_sum (B u)] at hu
  simp only [d, map_smul, LinearMap.BilinForm.dualBasis_repr_apply, smul_eq_mul,
    Fintype.sum_sum_type, orthPos, orthNeg, zero_mul, Finset.sum_const_zero, add_zero] at hu
  dsimp only
  rw [casimirOfBasis_act_highest B hn b v _ _ _ hv hvd hposDual hnegDual hTop hBracket, hu]
  simp [smul_smul, map_sum]
end CatLib.LieTheory
