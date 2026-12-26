/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Models.GradedVec.Scalar.Braided
public import CatLib.GroupTheory.AbelianTracePullback
public import CatLib.FusionCategory.Pointed.Braided.Classification.Properties
public import CatLib.FusionCategory.Pointed.Braided.SkeletalModels
public import CatLib.TensorCategory.PreMetricGroupOf
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section
open CatLib
/-!
# Classification of pointed braided fusion categories with a given group of simple objects
-/

universe w v u x

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- Pointed braided fusion categories over an algebraically closed field with a given finite
group of simple objects are classified by the third abelian cohomology group.

Route: EGNO Exercise 8.4.8. That every abelian 3-cocycle gives a fusion category with group of
simple objects `G` is `CatLib.TensorCategory.VecG.isFusion` and `CatLib.TensorCategory.VecG.isGroupOfSimples_single`;
Exercise 8.4.5, its self-braiding scalars, is `CatLib.TensorCategory.VecG.braiding_single_self`. That every
category occurs is `CatLib.TensorCategory.IsGroupOfSimples.exists_isBraidedEquivalence_to_vecG`: chosen fusion
isomorphisms give scalars `(ω, c)`, which satisfy the hexagon equations because the functor of the
group family is faithful and carries `c` to the braiding. That equivalences fixing the classes are
cohomologies is `CatLib.TensorCategory.VecG.exists_isBraidedEquivalence_fix_iff`. Departure from Exercise 8.4.6:
the cochain of such an equivalence is not read off its tensorator; the equivalence keeps the
self-braiding scalars (`CatLib.TensorCategory.IsBraidedEquivalence.exists_mulEquiv_braiding_self`), and cocycles
with the same diagonal are cohomologous by the injectivity half of the theorem of Eilenberg and Mac
Lane (`AbelianThreeCocycle.cochain_iff_diagonal`).  Forgetting the
identification, an equivalence gives an automorphism of `G` keeping these scalars, and the same
injectivity gives the orbit statement; its converse is
`CatLib.TensorCategory.VecG.isBraidedEquivalent_of_diag_eq`. -/
theorem pointedBraidedFusion_classified_by_abelianCohomology_proved (k : Type w) [Field k]
    [IsAlgClosed k] (G : Type x) [CommGroup G] [Finite G] :
    (∀ ζ : AbelianThreeCocycle.cocycles G kˣ,
      AdmitsFusion k (VecG k (AbelianThreeCocycle.associator ζ)) ∧ IsGroupOfSimples fun g : G => VecG.single k (AbelianThreeCocycle.associator ζ) g) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] (φ : G → C), AdmitsFusion k C → IsGroupOfSimples φ →
      ∃ (ζ : AbelianThreeCocycle.cocycles G kˣ) (F : C ⥤ VecG k (AbelianThreeCocycle.associator ζ))
        (_ : F.Braided), IsBraidedEquivalence k F ∧
          ∀ g, Nonempty (F.obj (φ g) ≅ VecG.single k (AbelianThreeCocycle.associator ζ) g)) ∧
    (∀ ζ ζ' : AbelianThreeCocycle.cocycles G kˣ,
      (∃ (F : VecG k (AbelianThreeCocycle.associator ζ) ⥤ VecG k (AbelianThreeCocycle.associator ζ')) (_ : F.Braided),
          IsBraidedEquivalence k F ∧ ∀ g, Nonempty (F.obj (VecG.single k (AbelianThreeCocycle.associator ζ) g) ≅ VecG.single k (AbelianThreeCocycle.associator ζ') g)) ↔
        Eq (α := AbelianThreeCocycle.Cohomology G kˣ) (QuotientGroup.mk ζ) (QuotientGroup.mk ζ')) ∧
    ∀ ζ ζ' : AbelianThreeCocycle.cocycles G kˣ,
      IsBraidedEquivalent k (VecG k (AbelianThreeCocycle.associator ζ)) (VecG k (AbelianThreeCocycle.associator ζ')) ↔
        ∃ f : MulAut G, AbelianThreeCocycle.pullClass f.toMonoidHom (QuotientGroup.mk ζ') =
          (QuotientGroup.mk ζ : AbelianThreeCocycle.Cohomology G kˣ) := by
  refine ⟨fun ζ => ⟨VecG.isFusion (k := k) (ω := AbelianThreeCocycle.associator ζ),
    VecG.isGroupOfSimples_single k (AbelianThreeCocycle.associator ζ)⟩, ?_, fun ζ ζ' => ?_,
    fun ζ ζ' => ⟨fun ⟨F, hB, hF⟩ => ?_, fun ⟨f, he⟩ => ?_⟩⟩
  · intro C _ _ _ _ _ φ hF hφ
    exact hφ.exists_isBraidedEquivalence_to_vecG
  · exact (VecG.exists_isBraidedEquivalence_fix_iff ζ ζ').trans
      ((AbelianThreeCocycle.cochain_iff_diagonal ζ ζ').trans
        (AbelianThreeCocycle.class_eq_iff_diagonal ζ ζ').symm)
  · change IsBraidedEquivalence k F at hF
    obtain ⟨e, -, he⟩ := IsBraidedEquivalence.exists_mulEquiv_braiding_self (k := k) (F := F) hF
      (VecG.isGroupOfSimples_single k (AbelianThreeCocycle.associator ζ))
      (VecG.isGroupOfSimples_single k (AbelianThreeCocycle.associator ζ'))
      (q := fun g => ζ.1.2 g g) (r := fun g => ζ'.1.2 g g)
      (VecG.braiding_single_self ζ) (VecG.braiding_single_self ζ')
    exact ⟨e, ((AbelianThreeCocycle.class_eq_pullClass_iff e.toMonoidHom ζ ζ').mpr
      fun g => (he g).symm).symm⟩
  · have h := (AbelianThreeCocycle.class_eq_pullClass_iff f.toMonoidHom ζ ζ').mp he.symm
    exact VecG.isBraidedEquivalent_of_diag_eq f fun g => (h g).symm

end CatLib.TensorCategory
