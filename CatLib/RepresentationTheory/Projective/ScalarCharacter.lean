/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:03:47 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.MinimalScalar

/-! # Scalar constituents of a twisted group algebra

An irreducible scalar action on a nonzero vector space is a line.
Its eigenvalues form a projective character with the original multiplier.
-/

public section
namespace CatLib.ProjectiveRep.Clifford
open Module

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    [Nontrivial M] {A : Subgroup G} {ψ : G → G → kˣ} {ρ : A → End k M}

/-- Lift the scalars to units, retaining their exact product rule. -/
theorem scalar_character (h : ∀ a, ∃ c : k, ρ a = c • 1) (unit : ρ 1 = 1)
    (mul : ∀ a b : A, ρ a * ρ b = (ψ a b : k) • ρ (a*b)) :
    ∃ χ : A → kˣ, (∀ a b : A, χ a * χ b = ψ a b * χ (a*b)) ∧
      ∀ a, ρ a = (χ a : k) • 1 := by
  choose c act using h
  have ne (a : A) : c a ≠ 0 := by
    intro e
    have eq := mul a a⁻¹
    rw [act a, e, zero_smul, zero_mul, mul_inv_cancel, unit] at eq
    exact smul_ne_zero (ψ _ _).ne_zero one_ne_zero eq.symm
  refine ⟨fun a => Units.mk0 _ (ne a), ?_, act⟩
  intro a b
  apply Units.ext
  change c a * c b = (ψ a b : k) * c (a*b)
  apply smul_left_injective k (one_ne_zero : (1 : End k M) ≠ 0)
  have eq := mul a b
  rw [act, act, act, smul_mul_assoc, one_mul, smul_smul, smul_smul] at eq
  exact eq

/-- A line is always stable under a scalar action. -/
theorem scalar_finrank (h : ∀ a, ∃ c : k, ρ a = c • 1)
    (irr : ∀ U : Submodule k M, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤) :
    finrank k M = 1 := by
  obtain ⟨x, nx⟩ := exists_ne (0 : M)
  let L := Submodule.span k ({x} : Set M)
  have hx : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
  have stable (v : M) (hv : v ∈ L) (a : A) : ρ a v ∈ L := by
    obtain ⟨c, e⟩ := h a
    rw [e, LinearMap.smul_apply, End.one_apply]
    exact L.smul_mem _ hv
  have top := (irr L stable).resolve_left (fun e => nx ((Submodule.mem_bot k).mp (e ▸ hx)))
  rw [← finrank_top k M, ← top]
  exact finrank_span_singleton nx

end CatLib.ProjectiveRep.Clifford
