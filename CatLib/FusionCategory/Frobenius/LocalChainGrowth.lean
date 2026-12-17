/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:29:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalChainAdjoint
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Strict growth and stabilization of the local chain -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Insert the unit at the central junction of X^k (X^k)*. -/
def generatorStep (X : C) [Simple X] (k : ℕ) : Retract (generator X k) (generator X (k+1)) := by
  induction k with
  | zero =>
    let := FusionCategory.simpleUnit (C := C) ℂ
    let : Mono (η_ X (Xᘁ : C)) := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (id_nonzero X)).1
    exact (Retract.ofIso (generatorZero X)).trans ((retractMono (η_ X (Xᘁ : C))).trans
      (Retract.ofIso ((ρ_ X) ⊗ᵢ (dualIso (ρ_ X)).symm).symm))
  | succ k ih =>
    exact (Retract.ofIso (squareProduct X (tensorPowerObject X k))).trans
      ((ih.map (tensorRight (Xᘁ : C) ⋙ tensorLeft X)).trans
        (Retract.ofIso (squareProduct X (tensorPowerObject X (k+1))).symm))

theorem chain_tensor (X : C) (k : ℕ) : IsTensorSubcategory (chain X k) :=
  generated_tensor _

theorem chain_mono (X : C) [Simple X] : Monotone (chain X) := by
  apply monotone_nat_of_le_succ
  intro k
  have hp := chain_tensor X (k+1)
  exact generated_le hp (of_retract hp (generatorStep X k) (mem_generated _))

/-- Conjugation moves the entire local category one step up the chain. -/
theorem chain_step (X : C) [Simple X] (k : ℕ) :
    chain X k ≤ preimage X (chain X (k+1)) := by
  have hp := chain_tensor X (k+1)
  have hl : localSubcategory X ≤ chain X (k+1) := by
    rw [← chain_one]
    exact chain_mono X (Nat.succ_le_succ (Nat.zero_le k))
  exact transport hp (hl _ (mem_generated _))
    (hp.of_iso (squareProduct X (tensorPowerObject X k)) (mem_generated _))

theorem chain_eq_iff (X : C) [Simple X] (k : ℕ) :
    chain X k = chain X (k+1) ↔ chain X k = adjointSubcategory (generated X) := by
  constructor
  · intro h
    have hs := chain_step X k
    rw [← h] at hs
    exact le_antisymm (chain_le_adjoint X k) (adjoint_le (chain_tensor X k) hs)
  · intro h
    exact le_antisymm (chain_mono X (Nat.le_succ k)) (h.symm ▸ chain_le_adjoint X (k+1))

theorem chain_lt_iff (X : C) [Simple X] (k : ℕ) :
    chain X k < chain X (k+1) ↔ chain X k ≠ adjointSubcategory (generated X) := by
  rw [lt_iff_le_and_ne, and_iff_right (chain_mono X (Nat.le_succ k))]
  exact not_congr (chain_eq_iff X k)

/-- Finitely many simple supports ensure the chain attains the adjoint subcategory. -/
theorem chain_reaches (X : C) [Simple X] :
    ∃ k : ℕ, chain X k = adjointSubcategory (generated X) := by
  let := SimpleClass.fintype ℂ C
  let S (k : ℕ) := {i : SimpleClass C | chain X k i.rep}
  have aux : ∃ n m : ℕ, n < m ∧ S n = S m := by
    obtain ⟨n,m,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite S
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨n,m,h,e⟩
    · exact ⟨m,n,h,e.symm⟩
  obtain ⟨n,m,lt,e⟩ := aux
  have back : chain X m ≤ chain X n := by
    intro Y hy
    apply ((chain_tensor X n).iff_support ℂ Y).mpr
    change simpleSupport (S n) Y
    rw [e]
    exact ((chain_tensor X m).iff_support ℂ Y).mp hy
  exact ⟨n,(chain_eq_iff X n).mp (le_antisymm (chain_mono X (Nat.le_succ n))
    ((chain_mono X lt).trans back))⟩

theorem chain_stabilizes (X : C) [Simple X] :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ k, 1 ≤ k → k < N → chain X k < chain X (k+1)) ∧
      (∀ k, N ≤ k → chain X k = adjointSubcategory (generated X)) := by
  have reaches := chain_reaches X
  let n := Nat.find reaches
  refine ⟨max 1 n, le_max_left _ _, ?_, ?_⟩
  · intro k hk lt
    exact (chain_lt_iff X k).mpr (Nat.find_min reaches
      ((lt_max_iff.mp lt).resolve_left (not_lt.mpr hk)))
  · intro k hk
    apply le_antisymm (chain_le_adjoint X k)
    have le : n ≤ k := le_trans (le_max_right _ _) hk
    rw [← Nat.find_spec reaches]
    exact chain_mono X le

end CatLib.Frobenius.LocalChain
