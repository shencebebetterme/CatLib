/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:28:11 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Gap
public import CatLib.FusionCategory.SuperWitt.BurnsideTransfer

/-! # The smallest prime index -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace TensorFunctor

open FiniteTensorCategory
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

theorem prime_gap {E : Type 1} [Category.{0} E] [BraidedFusionCategory k E] {p N : ℕ}
    (size : fusionGlobalFPDim (C := E) k = (N : ℝ)) (odd : Odd N)
    (least : ∀ q : ℕ, q.Prime → q ∣ N → p ≤ q)
    (Z : E) [Simple Z] (small : fusionFPDim k Z + 1 ≤ p) : fusionFPDim k Z = 1 := by
  have int := isIntegralFusion_of_odd_globalFPDim k (C := E) (n := (N : ℤ))
    (by exact_mod_cast odd) (by exact_mod_cast size)
  obtain ⟨d,pos,h⟩ := int.exists_pos_nat (SimpleClass.of Z)
  have div := int.simple_dimension_dvd_of_charZero size _ h
  rw [fusionFPDim_iso k (SimpleClass.repOfIso Z)] at h
  rw [h] at small ⊢
  suffices d = 1 by simp [this]
  by_contra ne
  have ge := least d.minFac (Nat.minFac_prime ne) ((Nat.minFac_dvd d).trans div)
  have le : (p : ℝ) ≤ d := by exact_mod_cast ge.trans (Nat.minFac_le pos)
  linarith

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [FusionCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F]

/-- Theorem 6.2. A cyclic group of the prescribed order acts by tensor
autoequivalences on a tensor model of the target. -/
theorem equivariantization_prime (d : DominantBySubobjects F)
    {p N : ℕ} (size : globalFPDim k C = N) (prime : p.Prime)
    (least : ∀ q : ℕ, q.Prime → q ∣ N → p ≤ q)
    (dim : globalFPDim k C / globalFPDim k D = (p : ℝ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nat.card G = p ∧ IsCyclic G ∧
      Equivariantization k F G := by
  by_cases two : p = 2
  · subst p
    exact equivariantization_two k d (by simpa using dim)
  have odd : Odd N := by
    by_contra e
    have even := Nat.not_odd_iff_even.mp e
    have le := least 2 Nat.prime_two even.two_dvd
    exact two (le_antisymm le prime.two_le)
  let := colimits k (F := F)
  let := FiniteRightAdjoint.isLeftAdjoint k F
  apply cyclic_of_gap k (Adjunction.ofIsLeftAdjoint F) d prime dim
  let := FusionCenter.centerRigid (C := C)
  let := FusionCategory.center k C
  let := BraidedFusionCategory.ofExisting k (Center C)
  have h : fusionGlobalFPDim (C := Center C) k = ((N^2 : ℕ) : ℝ) := by
    have w : fusionGlobalFPDim (C := C) k = N :=
      (finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k).symm.trans size
    rw [FusionCenter.globalFPDim_center k,w,Nat.cast_pow]
  intro Z s b
  exact prime_gap k h odd.pow (fun q r v => least q r (r.dvd_of_dvd_pow v)) Z b

end TensorFunctor
end CatLib
