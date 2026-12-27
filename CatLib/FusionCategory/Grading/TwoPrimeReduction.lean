/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:41:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.FusionCategory.Grading.SolvableExtension
public import CatLib.FusionCategory.Grading.PrimePowerTower
public import CatLib.GroupTheory.TwoPrimeSolvable

/-! # The neutral component in two-prime induction

A nontrivial faithful grading cuts down the dimension by its group order.
If the dimension involves only p and q, both the neutral dimension and the
group order involve only these primes. Burnside's theorem therefore applies
to the grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} {G : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ))

include hf hp hq dim in
/-- The neutral component of a nontrivial grading has smaller two-prime
dimension. In particular, this also covers p = q and zero exponents. -/
theorem neutral_two_prime_dimension (large : 1 < Nat.card G) :
    ∃ i j : ℕ, p ^ i * q ^ j < p ^ a * q ^ b ∧
      fusionGlobalFPDim (C := γ.Component 1) k = ((p ^ i * q ^ j : ℕ) : ℝ) := by
  let B := fusionBasedRingData (C := C) k
  have total : B.globalFPDim = ((p ^ a * q ^ b : ℕ) : ℝ) :=
    (fusionGlobalFPDim_eq_basedRing k).symm.trans dim
  obtain ⟨m, eq⟩ := B.card_grading_dvd γ (fusionBasedRingData_isFusion k).2 hf total
  have dvd : m ∣ p ^ a * q ^ b := eq ▸ dvd_mul_left _ _
  obtain ⟨x, y, dx, dy, prod⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp dx
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp dy
  refine ⟨i, j, ?_, ?_⟩
  · rw [← prod, eq]
    have pos : 0 < m := prod.symm ▸ Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    simpa using Nat.mul_lt_mul_of_pos_right large pos
  · rw [← prod, γ.globalFPDim_neutral_eq, γ.fpDim_neutralClasses]
    have size := B.globalFPDim_eq_card_mul_neutral γ (fusionBasedRingData_isFusion k).2 hf
    rw [total, eq, Nat.cast_mul, Nat.card_eq_fintype_card] at size
    exact mul_left_cancel₀ (by positivity : (Fintype.card G : ℝ) ≠ 0) size.symm

include hf hp hq dim in
/-- The induction step for any nontrivial faithful grading. -/
theorem solvable_of_two_prime [CharZero k] (large : 1 < Nat.card G)
    (ih : ∀ (D : Type u) [Category.{v} D] [FusionCategory k D] (i j : ℕ),
      p ^ i * q ^ j < p ^ a * q ^ b → fusionGlobalFPDim (C := D) k = ((p ^ i * q ^ j : ℕ) : ℝ) →
        IsSolvableFusion k D) : IsSolvableFusion k C := by
  let B := fusionBasedRingData (C := C) k
  have order := B.card_grading_dvd γ (fusionBasedRingData_isFusion k).2 hf
    ((fusionGlobalFPDim_eq_basedRing k).symm.trans dim)
  let := FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq G order
  obtain ⟨i, j, lt, eq⟩ := γ.neutral_two_prime_dimension hf hp hq dim large
  exact γ.solvable hf (ih (γ.Component 1) i j lt eq)

end CatLib.FusionGrading
