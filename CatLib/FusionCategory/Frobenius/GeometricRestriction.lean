/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:06:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleCharacter
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.TraceSplitting

/-! # Restriction to a dense geometric subgroup

Semisimplicity of an adically continuous arithmetic representation
passes to every subgroup with normal closure in the topological sense.
The proof identifies the two image algebras via linear equations on
matrix coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {G A V : Type} [Group G] [Group A] [TopologicalSpace A]
  [AddCommGroup V] [Module ℂ V] {L : Type} [NormedField L]
  {ι : ℂ →+* L} {ρ : Representation ℂ A V} {s : G →* A}

theorem span_on_closure [IsTopologicalGroup A] (c : PlaceContinuous ι ρ) (s : G →* A) :
    Submodule.span ℂ (range (pull ρ s)) =
      Submodule.span ℂ (range (pull ρ s.range.topologicalClosure.subtype)) := by
  let Z := Submodule.span ℂ (range (pull ρ s))
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨s g,subset_closure (show s g ∈ range s from ⟨_,rfl⟩)⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero Z).mp
  have h : IsClosed {x | Z.mkQ (ρ x) = 0} :=
    (c.map Z.mkQ).closed_equal (.const 0)
  exact closure_minimal (s := range s) (by
    rintro _ ⟨g,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero Z).mpr
      (Submodule.subset_span (show pull ρ s g ∈ range (pull ρ s) from ⟨_,rfl⟩))) h a.property

theorem NormalImage.normal [IsTopologicalGroup A] (h : NormalImage s) :
    s.range.topologicalClosure.Normal := by
  constructor
  intro x hx a
  have c : Continuous fun y => a * y * a⁻¹ := by fun_prop
  exact closure_minimal (s := range s)
    (by rintro _ ⟨g,rfl⟩; exact h a g) (isClosed_closure.preimage c) hx

theorem NormalImage.semisimple [IsTopologicalGroup A] [FiniteDimensional ℂ V]
    (h : NormalImage s) (c : PlaceContinuous ι ρ) (ss : ρ.IsSemisimpleRepresentation) :
    (pull ρ s).IsSemisimpleRepresentation := by
  have := h.normal
  rw [semisimple_iff_trace_separates,span_on_closure c s,← semisimple_iff_trace_separates]
  exact Boundary.normal_restriction ρ _ ss

/-- Taking semisimplification on the arithmetic group suffices even
when we test geometric semisimplicity on a discrete group. -/
theorem geometric_semisimplification [IsTopologicalGroup A] [FiniteDimensional ℂ V]
    (h : NormalImage s) (c : PlaceContinuous ι ρ) :
    ∃ τ : Representation ℂ A V, τ.IsSemisimpleRepresentation ∧
      (pull τ s).IsSemisimpleRepresentation ∧ PlaceContinuous ι τ ∧ character τ = character ρ := by
  obtain ⟨τ,ss,t,e⟩ := semisimple_character c
  exact ⟨τ,ss,h.semisimple t ss,t,e⟩

end CatLib.Frobenius.External.Companion
