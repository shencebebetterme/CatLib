/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:09:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CohomologyAction
public import CatLib.FusionCategory.Frobenius.AlternatingRoots
public import CatLib.FusionCategory.Frobenius.SemisimpleCharacter
public import CatLib.FusionCategory.Frobenius.CurvePlaces

/-! # The quotient by the geometric invariants

A continuous representation on the quotient, realized on the vector
space of a complement. No invariant complement or semisimplicity is
required. Purity of an element passes to both diagonal blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion

open Module

variable {A B V W U : Type} [Group A] [TopologicalSpace A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W} {σ : Representation ℂ A U}

omit [TopologicalSpace A] in
theorem roots_of_character_sum (h : ∀ a, character ρ a = character τ a + character σ a)
    (a : A) : (ρ a).charpoly.roots = (τ a).charpoly.roots + (σ a).charpoly.roots := by
  apply multiset_of_powers (zero_not_root ((Group.isUnit a).map ρ))
  · simp [zero_not_root ((Group.isUnit a).map τ),zero_not_root ((Group.isUnit a).map σ)]
  intro n _
  simp only [Multiset.map_add,Multiset.sum_add,← power_trace_roots,
    ← map_pow ρ,← map_pow τ,← map_pow σ]
  exact h (a^n)

omit [TopologicalSpace A] in
theorem PureAt.split {a : A} (p : PureAt ρ a)
    (h : ∀ x, character ρ x = character τ x + character σ x) : PureAt τ a ∧ PureAt σ a := by
  unfold PureAt at p
  rw [roots_of_character_sum h] at p
  exact ⟨fun z hz => p _ (Multiset.mem_add.mpr (Or.inl hz)),
    fun z hz => p _ (Multiset.mem_add.mpr (Or.inr hz))⟩

variable [Group B] [TopologicalSpace B] [CompactSpace B] [T2Space A] [IsTopologicalGroup A]
  {i : B →* A} (N : NormalInclusion i) {S : Submodule ℂ V}
  (b : IsCompl (pull ρ i).invariants S)

namespace NormalInclusion

variable (ρ) in
include N in
omit [FiniteDimensional ℂ V] in
theorem stable (a : A) (v : V) (m : v ∈ (pull ρ i).invariants) :
    ρ a v ∈ (pull ρ i).invariants := ((N.coefficients ρ).h0 a ⟨v,m⟩).property

def quotient := Diagonal.outside b ρ (N.stable ρ)

theorem character (a : A) : Companion.character ρ a =
    Companion.character (N.coefficients ρ).h0 a + Companion.character (N.quotient b) a := by
  have e : (N.coefficients ρ).h0 a = Diagonal.block ρ b a := by
    apply LinearMap.ext
    intro v
    exact (Submodule.projectionOnto_apply_of_mem_left b (N.stable ρ a v v.property)).symm
  unfold Companion.character
  rw [e]
  exact (Diagonal.block_trace b ρ a).symm

omit [FiniteDimensional ℂ V] in
theorem quotient_continuous {K : Type} [NormedField K] {κ : ℂ →+* K} (c : PlaceContinuous κ ρ) :
    PlaceContinuous κ (N.quotient b) := c.map (Diagonal.projectEnd b.symm)

end NormalInclusion
omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] in
theorem PureAt.of_pow {a : A} {n : ℕ} (hn : 0 < n) (pure : PureAt ρ (a^n)) : PureAt ρ a := by
  intro x hx
  have h := (End.hasEigenvalue_iff_isRoot_charpoly (ρ a) x).mpr
    ((Polynomial.mem_roots (ρ a).charpoly_monic.ne_zero).mp hx)
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn.ne').mp ?_
  rw [← norm_pow]
  apply pure
  rw [map_pow,Polynomial.mem_roots (ρ a ^ n).charpoly_monic.ne_zero]
  exact (End.hasEigenvalue_iff_isRoot_charpoly (ρ a ^ n) _).mp (h.pow n)

omit [FiniteDimensional ℂ V] in
theorem NormalInclusion.h0_trivial (N : NormalInclusion i) (ρ : Representation ℂ A V)
    (g : B) : (N.coefficients ρ).h0 (i g) = 1 :=
  LinearMap.ext fun v => Subtype.ext (v.property g)

end CatLib.Frobenius.External.Companion
