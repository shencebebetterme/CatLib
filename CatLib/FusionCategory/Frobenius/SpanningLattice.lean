/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:58:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Integral eigenvalues from a stable spanning subgroup

Restriction of scalars on a full lattice over a ring of integers
gives a finitely generated additive subgroup spanning the complex space.
No discreteness in the Archimedean topology is required.
-/

@[expose] public section
namespace CatLib.Frobenius.Constituent
open Module
set_option backward.isDefEq.respectTransparency false

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

def StableSpan (ρ : Representation ℂ G V) : Prop :=
  ∃ L : Submodule ℤ V, L.FG ∧ Submodule.span ℂ (L : Set V) = ⊤ ∧
    ∀ g v, v ∈ L → ρ g v ∈ L

/-- Project the subgroup to the nonzero quotient by the image of
`ρ g - x I`. The induced action of `g` is scalar multiplication by `x`. -/
theorem integral_of_stable_span [FiniteDimensional ℂ V] {T : End ℂ V}
    (L : Submodule ℤ V) (fg : L.FG) (span : Submodule.span ℂ (L : Set V) = ⊤)
    (stable : ∀ v ∈ L, T v ∈ L) {x : ℂ} (hx : End.HasEigenvalue T x) :
    IsIntegral ℤ x := by
  let D := LinearMap.range (T - x • 1)
  let q := D.mkQ.restrictScalars ℤ
  have ne : L.map q ≠ ⊥ := by
    intro hz
    rw [End.hasEigenvalue_iff,End.eigenspace_def] at hx
    apply hx
    rw [LinearMap.ker_eq_bot_iff_range_eq_top]
    apply top_unique
    rw [← span]
    apply Submodule.span_le.mpr
    intro v hv
    have he : q v ∈ L.map q := ⟨v,hv,rfl⟩
    rw [hz] at he
    exact (Submodule.Quotient.mk_eq_zero D).mp ((Submodule.mem_bot ℤ).mp he)
  refine isIntegral_of_smul_mem_submodule (L.map q) ne (fg.map q) x ?_
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨T v,stable v hv,?_⟩
  change D.mkQ (T v) = x • D.mkQ v
  rw [← map_smul,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero D).mpr ⟨v,rfl⟩

theorem StableSpan.integral [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (h : StableSpan ρ) (g : G) {x : ℂ} (hx : End.HasEigenvalue (ρ g) x) :
    IsIntegral ℤ x := by
  obtain ⟨L,fg,span,stable⟩ := h
  exact integral_of_stable_span L fg span (stable g) hx

end CatLib.Frobenius.Constituent
