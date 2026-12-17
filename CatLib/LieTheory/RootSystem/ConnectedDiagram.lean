/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:47:44 +08:00
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! # Connected Dynkin diagrams and irreducible root systems -/

@[expose] public section
namespace CatLib.LieTheory
open RootPairing Set

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] [Nontrivial M] (b : P.Base)

/-- A reduced crystallographic root system of positive rank is irreducible precisely
when every two simple roots are connected by a path of nonzero Cartan entries. -/
theorem irreducible_iff_dynkin_connected : P.IsIrreducible ↔
    ∀ i j : b.support, Relation.ReflTransGen (fun a c => b.cartanMatrix c a ≠ 0) i j := by
  classical
  constructor
  · intro h i j
    exact b.induction_on_cartanMatrix _ (.refl : Relation.ReflTransGen _ i i)
      fun _ _ path edge => path.tail edge
  · intro conn
    apply IsIrreducible.mk' P
    intro q hq hne
    let Q : P.invtRootSubmodule := ⟨q, P.mem_invtRootSubmodule_iff.mpr hq⟩
    obtain ⟨i, hi⟩ : ∃ i : b.support, P.root i ∈ q := by
      by_contra! hn
      apply hne
      apply eq_bot_iff.mpr
      intro x hx
      apply P.toPerfPair.injective
      rw [map_zero]
      apply b.toCoweightBasis.ext
      intro i
      rw [b.toCoweightBasis_apply]
      exact RootPairing.invtRootSubmodule.le_ker_coroot' Q (hn i) hx
    have along {j : b.support} (path : Relation.ReflTransGen (fun a c : b.support => b.cartanMatrix c a ≠ 0) i j) :
        P.root j ∈ q := by
      induction path with
      | refl => exact hi
      | @tail u v path edge ih =>
        by_contra hv
        have hz : P.coroot' v (P.root u) = 0 := RootPairing.invtRootSubmodule.le_ker_coroot' Q hv ih
        exact edge ((b.cartanMatrix_apply_eq_zero_iff_symm).mpr
          ((b.cartanMatrix_apply_eq_zero_iff_pairing).mpr hz))
    apply top_unique
    rw [← b.toWeightBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    simpa using along (conn i j)

end CatLib.LieTheory
