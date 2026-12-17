/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:07:06 +08:00
-/
import CatLib.GroupTheory.TwinCyclic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Standalone clients for relative uniqueness of cochains in Corollary II.12. -/

open CatLib

-- The absolute case N = 1 gives H²(H,A) = 0 for cyclic H and divisible A.
example {H A : Type*} [Group H] [IsCyclic H] [CommGroup A] [RootableBy A ℕ]
    (α : GroupMultiplier H A) :
    ∃ c : H → A, c 1 = 1 ∧ ∀ x y, α.value x y * c (x*y) = c x * c y := by
  have res : ∀ a b : H, a ∈ (⊥ : Subgroup H) → b ∈ (⊥ : Subgroup H) → α.value a b = 1 := by
    intro a b ha _
    rw [Subgroup.mem_bot.mp ha, α.left]
  have comm : ∀ x a b : H, a ∈ (⊥ : Subgroup H) → a*x = x*b → α.value a x = α.value x b := by
    intro x a b ha h
    rw [Subgroup.mem_bot.mp ha, one_mul] at h
    have hb : b = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    rw [Subgroup.mem_bot.mp ha, hb, α.left, α.right]
  let : IsCyclic (H ⧸ (⊥ : Subgroup H)) :=
    isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  obtain ⟨c, h1, h⟩ := α.exists_gauge_of_cyclic_quotient ⊥ res comm
  exact ⟨c, h1 1 (Subgroup.one_mem _), h⟩

-- In particular, the gauge over ℂ fixes every basis vector of the common subalgebra.
example {G : Type*} [Group G] {ω : G → G → G → ℂˣ} {H : Subgroup G}
    {γ ψ : H → H → ℂˣ} (hγ : IsSubgroupAlgebraCochain ω H γ)
    (hψ : IsSubgroupAlgebraCochain ω H ψ) (N : Subgroup H) [N.Normal] [IsCyclic (H ⧸ N)]
    (res : ∀ a b : H, a ∈ N → b ∈ N → γ a b = ψ a b)
    (comm : ∀ x a b : H, a ∈ N → a*x = x*b → γ a x / γ x b = ψ a x / ψ x b) :
    ∃ c : H → ℂˣ, (∀ a : N, c a = 1) ∧ ∀ a b, γ a b * c (a*b) = c a * c b * ψ a b := by
  obtain ⟨c, hN, h⟩ := hγ.exists_gauge_of_cyclic_quotient hψ N res comm
  exact ⟨c, fun a => hN a a.property, h⟩

#print axioms CatLib.GroupMultiplier.exists_gauge_of_cyclic_quotient
#print axioms CatLib.IsSubgroupAlgebraCochain.exists_gauge_of_cyclic_quotient
