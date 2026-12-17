/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:38:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BasisPair

/-! # Comparison of two norms through a filtration

Restriction and quotient preserve the same multiplicative bound in
both directions. The comparison holds on every vector of a piece,
so it can be used again at the next step.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BasisPair
open Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (b : BasisPair k V)
    {d : BasisPair k W} {K : ℝ≥0}

def Width (K : ℝ≥0) : Prop :=
  ∀ x, coordSupNorm v b.fst x ≤ coordSupNorm v b.snd x ∧
    coordSupNorm v b.snd x ≤ coordSupNorm v b.fst x * K

include hv

theorem exists_restriction [Module.Finite k V] [Module.Finite k W] (i : W →ₗ[k] V)
    (hi : Function.Injective i) : ∃ d, b.Restricts v d i := by
  obtain ⟨a, _, ha⟩ := InducedBases.exists_of_exact hv hi (LinearMap.exact_map_mkQ_range i)
    (LinearMap.range i).mkQ_surjective b.fst
  obtain ⟨z, _, hz⟩ := InducedBases.exists_of_exact hv hi (LinearMap.exact_map_mkQ_range i)
    (LinearMap.range i).mkQ_surjective b.snd
  exact ⟨⟨a,z⟩, ha.restrict, hz.restrict⟩

theorem exists_projection [Module.Finite k V] [Module.Finite k W] (p : V →ₗ[k] W)
    (hp : Function.Surjective p) : ∃ d, b.Projects v d p := by
  obtain ⟨_, a, ha⟩ := InducedBases.exists_of_exact hv (LinearMap.ker p).subtype_injective
    (LinearMap.exact_subtype_ker_map p) hp b.fst
  obtain ⟨_, z, hz⟩ := InducedBases.exists_of_exact hv (LinearMap.ker p).subtype_injective
    (LinearMap.exact_subtype_ker_map p) hp b.snd
  exact ⟨⟨a,z⟩, ⟨ha.project, ha.lift⟩, hz.project, hz.lift⟩

variable {v b}

theorem Width.bounds (h : b.Width v K) (hK : 0 < K) :
    0 ≤ b.cost v 0 ∧ b.cost v (Real.log K) ≤ 0 := by
  have hh (x : V) : (coordSupNorm v b.snd x : ℝ) ≤ Real.exp (Real.log K) * coordSupNorm v b.fst x := by
    rw [Real.exp_log (NNReal.coe_pos.mpr hK), mul_comm]
    exact_mod_cast (h x).2
  simp only [cost, zero_mul, sub_zero, sub_nonpos]
  refine ⟨detValue_nonneg _ hv _ _ fun x => (h x).1, ?_⟩
  simpa using detValue_le_of_coordSupNorm_le v hv b.snd b.fst b.snd _ hh

omit hv

theorem Restricts.width {i : W →ₗ[k] V} (h : b.Restricts v d i)
    (hb : b.Width v K) : d.Width v K := by
  intro x
  rw [h.1, h.2]
  exact hb _

theorem Projects.width {p : V →ₗ[k] W} (h : b.Projects v d p)
    (hb : b.Width v K) : d.Width v K := by
  intro y
  constructor
  · obtain ⟨x, rfl, hx⟩ := h.2.2 y
    exact (h.1.1 x).trans ((hb x).1.trans hx)
  · obtain ⟨x, rfl, hx⟩ := h.1.2 y
    exact (h.2.1 x).trans ((hb x).2.trans (mul_le_mul_left hx _))

theorem Projects.agree {p : V →ₗ[k] W} (h : b.Projects v d p) {m : W → ℝ≥0}
    (hm : ∀ x, m (p x) ≤ coordSupNorm v b.fst x)
    (hl : ∀ y, ∃ x, p x = y ∧ coordSupNorm v b.fst x ≤ m y) :
    ∀ y, coordSupNorm v d.fst y = m y := by
  intro y
  apply le_antisymm
  · obtain ⟨x, rfl, hx⟩ := hl y
    exact (h.1.1 x).trans hx
  · obtain ⟨x, rfl, hx⟩ := h.1.2 y
    exact (hm x).trans hx

end CatLib.Frobenius.BasisPair
