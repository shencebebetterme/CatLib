/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Pointed.Braided.Classification.Properties
public import CatLib.FusionCategory.Pointed.Braided.Correspondence
public import CatLib.FusionCategory.Pointed.Braided.PreMetricGroupExists
public import CatLib.TensorCategory.AbelianCocycleCategory
public import CatLib.TensorCategory.PreMetricGroupOf
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section
open CatLib
/-!
# Proof: pointed braided fusion categories correspond to pre-metric groups

* `CatLib.TensorCategory.pointedBraidedFusion_classified_by_preMetricGroup_proved`.
-/

universe w v u v' u' x

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory groupCohomology

/-- Pointed braided fusion categories over an algebraically closed field up to braided
equivalence correspond to pre-metric groups up to isomorphism.

Route: the self-braiding scalars form a quadratic form (`exists_preMetricGroup_of_isPointed`, for
Lemma 8.4.2, from the double braiding); each category has a skeletal model with classes matched
(`IsGroupOfSimples.exists_isBraidedEquivalence_to_vecG`, for Exercises 8.4.3 and 8.4.8); cocycles
with equal diagonals are cohomologous by the injectivity in the theorem of Eilenberg and Mac Lane,
8.4.9 (`IsAbelianMulCocycle₃.exists_coboundary_of_diag_eq_one`), hence by Exercise 8.4.6 their
models are braided equivalent (`VecG.isBraidedEquivalent_of_diag_eq`); an equivalence preserves
the scalars (`IsBraidedEquivalence.exists_mulEquiv_braiding_self`); every form occurs by the
surjectivity in 8.4.9 (`exists_isAbelianMulCocycle₃_diag_eq`).
Departure: the bijection is obtained from these facts and not from the equivalence with the
category of pre-metric groups of the source, so that Exercise 8.4.13, which shows that functor
faithful, is not needed. The injectivity is proved on cocycles, in place of the braided functor to
vector spaces of Corollary 9.9.24, and the surjectivity with a bilinear form on a free abelian
group, in place of Example 8.23.10. -/
theorem pointedBraidedFusion_classified_by_preMetricGroup_proved (k : Type w) [Field k]
    [IsAlgClosed k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], AdmitsFusion k C → CatLib.IsPointedTensorCategory (C := C) →
      ∃ P : PreMetricGroup.{0} kˣ, IsPreMetricGroupOf k C P) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D]
      [MonoidalCategory D] [BraidedCategory D], AdmitsFusion k C → CatLib.IsPointedTensorCategory (C := C) → AdmitsFusion k D →
      CatLib.IsPointedTensorCategory (C := D) → ∀ (P : PreMetricGroup.{x} kˣ) (P' : PreMetricGroup.{x} kˣ),
        IsPreMetricGroupOf k C P → IsPreMetricGroupOf k D P' →
          (IsBraidedEquivalent k C D ↔ Nonempty (P.form.IsometryEquiv P'.form))) ∧
    ∀ P : PreMetricGroup.{x} kˣ,
      ∃ (C : Type (max 1 x)) (_ : Category.{w} C) (_ : Preadditive C) (_ : Linear k C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C),
        AdmitsFusion k C ∧ CatLib.IsPointedTensorCategory (C := C) ∧ IsPreMetricGroupOf k C P := by
  refine ⟨fun C _ _ _ _ _ hC hp => ?_, ?_, fun P => ?_⟩
  · exact exists_preMetricGroup_of_isPointed k C hp
  · intro C _ _ _ _ _ D _ _ _ _ _ hC _ hD _ P P' hP hP'
    obtain ⟨a, ha, hq⟩ := hP
    obtain ⟨b, hb, hr⟩ := hP'
    obtain ⟨ζ, F, _, hF, hFfix⟩ := ha.exists_isBraidedEquivalence_to_vecG (k := k)
    obtain ⟨ζ', F', _, hF', hFfix'⟩ := hb.exists_isBraidedEquivalence_to_vecG (k := k)
    rw [QuadraticMap.nonempty_isometryEquiv_iff_exists_mulEquiv]
    exact isBraidedEquivalent_iff_exists_mulEquiv_of_models ha hb
      (fun g => hq g _ ⟨Iso.refl _⟩) (fun h => hr h _ ⟨Iso.refl _⟩) hF hFfix hF' hFfix'
  · obtain ⟨ζ, hf, hs, hq⟩ := VecG.exists_braiding_self_eq_of_preMetricGroup P
    exact ⟨VecG k (mulAbelianCocycles₃.toCocycle ζ), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hf, hs.isPointed, _, hs, hq⟩

end CatLib.TensorCategory
