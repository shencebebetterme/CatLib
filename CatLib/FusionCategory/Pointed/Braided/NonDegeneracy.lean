/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.GradedVec.Scalar.Braided
public import CatLib.FusionCategory.Pointed.Braided.PreMetricGroupExists
public import CatLib.TensorCategory.PreMetricGroupOf
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section
open CatLib
/-!
# Non-degeneracy of a pointed braided fusion category and of its quadratic form

* `CatLib.TensorCategory.hasTrivialMugerCenter_iff_polarNondegenerate_proved`.
-/

universe w v u x

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A pointed braided fusion category has trivial Müger centre exactly when the quadratic form
of its pre-metric group is non-degenerate, that is, when the polar form is an isomorphism onto
the characters.

Route: the published proof reads non-degeneracy off the classification as `C(G, q)` and the
S-matrix `b` of that model, which comes from the balancing of its twist `θ = q`. Here the double
braiding of two simple objects is computed directly as the polar of the self-braiding scalars
(`IsGroupOfSimples.doubleBraiding_eq_polar`, from `braiding_tensor_self_of_smul`), which also
gives the quadratic form (`exists_preMetricGroup_of_isPointed`); transparency is tested on simple
objects (`IsGroupOfSimples.hasTrivialMugerCenter_iff_polarNondegenerate`,
`hasTrivialMugerCenter_iff_forall_simple`); injectivity onto the characters gives bijectivity by
independence of characters (`QuadraticMap.polarNondegenerate_iff_bijective_units`). No spherical
structure, twist or classification is used, nor that the characteristic is zero. -/
theorem hasTrivialMugerCenter_iff_polarNondegenerate_proved (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (hC : AdmitsFusion k C) (hp : CatLib.IsPointedTensorCategory (C := C)) :
    (∃ P : PreMetricGroup.{0} k, IsPreMetricGroupOf k C P) ∧
      ∀ P : PreMetricGroup.{x} k, IsPreMetricGroupOf k C P →
        (HasTrivialMugerCenter C ↔ P.form.IsMetric) ∧
          (P.form.IsMetric ↔ Function.Bijective P.form.asQuadraticMap.polarBilin) := by
  refine ⟨exists_preMetricGroup_of_isPointed.{0} k C hp, fun P hP => ?_⟩
  obtain ⟨f, hf, hq⟩ := hP
  refine ⟨?_, P.form.isMetric_iff_bijective⟩
  simp only [PreMetricForm.IsMetric, polarization, div_eq_one]
  exact hf.hasTrivialMugerCenter_iff_radical (q := P.form.q) fun g => hq g _ ⟨Iso.refl _⟩

end CatLib.TensorCategory
