/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:21:01 +08:00
-/
module

public import CatLib.FusionRing.Analysis.MinimalSupport
public import CatLib.FusionRing.Analysis.StandardRestriction

/-! # The obstruction to being a bishift at the Fourier endpoint

Liu–Palcoux–Wu, Question 6.15. Passing to the intrinsic weights isolates
the additional support condition which dual Schur positivity supplies.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Real Finset WeightedLp
open scoped Classical ComplexOrder
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.size
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

variable {P} {b d x : I → ℂ}

theorem standard_shift (hb : Function.support b ⊆ P.standardAtoms)
    (hd : Function.support d ⊆ P.standardAtoms) (s : P.standard.RightShift b d) :
    P.RightShift b d := by
  refine ⟨standard_biprojection hb s.base,s.projection,?_,?_⟩
  · rw [← standard_size hb,← standard_size hd,s.mass]
  have e := congrArg P.standard.fourier s.fixed
  rw [P.standard.fourier_convolution,map_smul,standard_fourier hb,standard_fourier hd,
    standard_size hb] at e
  apply P.fourier.injective
  rw [P.fourier_convolution,map_smul,e]

variable [FiniteDimensional ℂ A]

theorem Bishift.standard_inverseRange (h : P.Bishift b x) (u : P.transform.Bound 1) :
    Function.support (P.inverseRange x) ⊆ P.standardAtoms := by
  obtain ⟨n,q,d,y,hq,hd,e⟩ := h
  rw [inverseRange,fourierRange,(bishift_supports u n hq hd e).2.2]
  exact hq.support.trans (hq.base.minimizer.standard_support u)

namespace Minimizer
variable (h : P.Minimizer x) (u : P.transform.Bound 1)
include h u

theorem shifts_of_standard_differences
    (a : Function.support (P.standard.differences x) ⊆ P.standardAtoms) :
    P.RightShift (supportProj (P.standard.differences x)) (supportProj x) ∧
      P.DualShift (supportProj (P.standard.differences x)) (P.standard.fourierRange x) := by
  have s := h.standard u
  have d := (supportProj_support x).le.trans (h.standard_support u)
  have v := (supportProj_support _).le.trans a
  exact ⟨standard_shift v d (s.rightShift P.standard_multiplicative),
    standard_dualShift v (s.dualShift P.standard_multiplicative)⟩

theorem bishift_of_standard_differences
    (a : Function.support (P.standard.differences x) ⊆ P.standardAtoms) :
    P.Bishift (supportProj (P.standard.differences x)) x := by
  obtain ⟨d,q⟩ := h.shifts_of_standard_differences u a
  refine ⟨h.nonzero,_,_,x,q,d,?_⟩
  have e : x * supportProj x = x :=
    (support_mul_iff (indicator_projection _)).mpr (supportProj_support _).ge
  apply P.fourier.injective
  rw [e,P.fourier_convolution,LinearEquiv.apply_symm_apply,← standard_fourier
    (h.standard_support u)]
  exact (P.standard.trace_positive.range_mul _).symm

theorem standard_differences_of_range (a : Function.support (P.inverseRange x) ⊆ P.standardAtoms) :
    Function.support (P.standard.differences x) ⊆ P.standardAtoms := by
  have v : P.standard.fourierRange x = P.fourierRange x := by
    rw [fourierRange,fourierRange,standard_fourier (h.standard_support u)]
    apply P.standard.trace_positive.range_unique (P.trace_positive.range_projection _)
    exact P.trace_positive.range_mul_iff _
  have e : P.standard.inverseRange x = P.inverseRange x := by
    apply P.standard.fourier.injective
    rw [inverseRange,LinearEquiv.apply_symm_apply,v,standard_fourier a,inverseRange,
      LinearEquiv.apply_symm_apply]
  intro i hi
  have p := (h.standard u).saturated P.standard_multiplicative (j := i) hi
  have n := P.standard.trace_positive.size_pos
    ((map_ne_zero_iff _ P.standard.fourier.injective).mpr h.nonzero)
  rw [e] at p
  exact a (norm_pos_iff.mp (p.symm ▸ n))

/-- A minimizer at endpoint constant one is a bishift exactly when
the inverse image of its Fourier range only uses atoms of intrinsic
weight. No assumption on the dual convolution is needed. -/
theorem bishift_criterion :
    (∃ b, P.Bishift b x) ↔ Function.support (P.inverseRange x) ⊆ P.standardAtoms :=
  ⟨fun ⟨_,s⟩ => s.standard_inverseRange u,
    fun a => ⟨_,h.bishift_of_standard_differences u (h.standard_differences_of_range u a)⟩⟩

theorem bishift_iff_differences :
    (∃ b, P.Bishift b x) ↔ Function.support (P.standard.differences x) ⊆ P.standardAtoms :=
  ⟨fun ⟨_,s⟩ => h.standard_differences_of_range u (s.standard_inverseRange u),
    fun a => ⟨_,h.bishift_of_standard_differences u a⟩⟩

end Minimizer

end CatLib.FusionBialgebra
