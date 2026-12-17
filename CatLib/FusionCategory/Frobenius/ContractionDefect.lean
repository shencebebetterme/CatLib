/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:07:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubmoduleDefect

/-! # Determinant cost of one middle contraction

Pull back the ordered pair of norms on the sum along the insertion
and push it down along the previous contractions. The two one-sided
comparisons with the actual endpoint norms suffice for the estimate.
On a sum of two subspaces the result only needs a bound on the second
component of each decomposition of the inserted vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k V W Z : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    [AddCommGroup Z] [Module k Z] [Module.Finite k Z]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e f : Basis ι k W)

include hv

theorem detValue_subquotient_le (η β : Basis κ k Z) (hle : ∀ z, coordSupNorm v η z ≤ coordSupNorm v β z)
    (h : V →ₗ[k] Z) (hi : Function.Injective h) (ρ : V →ₗ[k] W)
    (insert : ∀ x, ∃ y, ρ y = x ∧ coordSupNorm v η (h y) ≤ coordSupNorm v e x)
    (lift : ∀ y, coordSupNorm v f (ρ y) ≤ coordSupNorm v β (h y)) :
    detValue v e f ≤ detValue v η β := by
  have hp : Function.Surjective ρ := fun x => (insert x).imp fun _ hx => hx.1
  obtain ⟨a, _, ha⟩ := InducedBases.exists_of_exact hv hi (LinearMap.exact_map_mkQ_range h)
    (LinearMap.range h).mkQ_surjective η
  obtain ⟨b, _, hb⟩ := InducedBases.exists_of_exact hv hi (LinearMap.exact_map_mkQ_range h)
    (LinearMap.range h).mkQ_surjective β
  have hr := (detValue_exact_le v hv hi (LinearMap.exact_map_mkQ_range h) ha hb hle).1.2
  obtain ⟨_, c, hc⟩ := InducedBases.exists_of_exact hv (LinearMap.ker ρ).subtype_injective
    (LinearMap.exact_subtype_ker_map ρ) hp a
  obtain ⟨_, d, hd⟩ := InducedBases.exists_of_exact hv (LinearMap.ker ρ).subtype_injective
    (LinearMap.exact_subtype_ker_map ρ) hp b
  have hq := (detValue_exact_le v hv (LinearMap.ker ρ).subtype_injective
    (LinearMap.exact_subtype_ker_map ρ) hc hd (ha.ordered hb hle).1).2.2
  let t := c.indexEquiv e
  have h1 : 0 ≤ detValue v (c.reindex t) e := by
    apply detValue_nonneg v hv
    intro x
    obtain ⟨y, rfl, hy⟩ := insert x
    rw [coordSupNorm_reindex]
    exact (hc.project y).trans ((ha.restrict _).le.trans hy)
  have h2 : 0 ≤ detValue v f (d.reindex t) := by
    apply detValue_nonneg v hv
    intro x
    obtain ⟨y, rfl, hy⟩ := hd.lift x
    rw [coordSupNorm_reindex]
    exact (lift y).trans ((hb.restrict _).ge.trans hy)
  refine le_trans ?_ (hq.trans hr)
  rw [← detValue_reindex v c d t, detValue_trans v (c.reindex t) e _, detValue_trans v e f (d.reindex t)]
  exact (le_add_of_nonneg_right h2).trans (le_add_of_nonneg_left h1)

theorem contraction_defect (d d₀ : Basis κ k Z) (A B : Submodule k Z)
    (hs : SplitsSum v d₀ A B) (h : V →ₗ[k] ↥(A ⊔ B)) (hi : Function.Injective h)
    (ρ : V →ₗ[k] W)
    (insert : ∀ x, ∃ y, ρ y = x ∧ coordSupNorm v d (h y : Z) ≤ coordSupNorm v e x)
    (lift : ∀ y (a : A) (b : B), (a : Z) + (b : Z) = h y →
      coordSupNorm v f (ρ y) ≤ coordSupNorm v d (b : Z)) :
    detValue v e f ≤ (FiltrationSquare.ofSubmodules v hv d d₀ A B hs).theta := by
  obtain ⟨q, hq, _, he⟩ := restrictedChange_defect v hv d d₀ A B hs
  refine le_trans ?_ he.ge
  apply detValue_subquotient_le v hv e f _ q _ h hi ρ
  · intro x
    obtain ⟨y, hy, hy'⟩ := insert x
    exact ⟨y, hy, by rw [restrictionBasis_norm]; exact hy'⟩
  · intro y
    obtain ⟨z, hz, hn⟩ := hq.lift (h y)
    rw [coordSupNorm_prod, restrictionBasis_norm, restrictionBasis_norm] at hn
    exact (lift y z.1 z.2 (congrArg Subtype.val hz)).trans ((le_max_right _ _).trans hn)
  · intro z
    obtain ⟨y, rfl, hy⟩ := hq.lift z
    rw [restrictionBasis_norm]
    exact (addition_contractive v hv A B d _ _ (restrictionBasis_norm v hv d A)
      (restrictionBasis_norm v hv d B) y).trans hy

end CatLib.Frobenius
