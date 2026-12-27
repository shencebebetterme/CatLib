/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:02:37 +08:00
-/
import CatLib.TwoCategory.MonoidalBimodule.Comparison

/-! # Commuting braided actions over an arbitrary field -/
open CategoryTheory Limits MonoidalCategory CatLib CatLib.TensorCategory
open CatLib.TwoCategory.MonoidalBimodule

universe v
variable {k : Type*} [Field k] {C D M : Type (v+1)}
  [Category.{v} C] [Category.{v} D] [Category.{v} M]
  [Preadditive C] [Preadditive D] [Preadditive M]
  [Linear k C] [Linear k D] [Linear k M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory M]
  [BraidedCategory C] [BraidedCategory D]
  [AdmitsFiniteAbelian k C] [AdmitsFiniteAbelian k D] [AdmitsFiniteAbelian k M]

attribute [local instance] productBraiding

example (hm : IsRightExactBilinear k (curriedTensor M)) :
    HasFiniteColimits (Center M) ∧ PreservesFiniteColimits (Center.forget M) ∧
      ReflectsFiniteColimits (Center.forget M) := by
  let := AdmitsLocallyFinite.toAbelian k M
  obtain ⟨h,p,r,_⟩ := finiteColimits_center hm
  exact ⟨h,p,r⟩

example (hc : IsRightExactBilinear k (curriedTensor C))
    (hd : IsRightExactBilinear k (curriedTensor D))
    (hm : IsRightExactBilinear k (curriedTensor M)) :
    letI := monoidalPreadditive_of_isRightExactBilinear k M hm
    letI := monoidalLinear_of_isRightExactBilinear hm
    ∃ (E : Type (v+1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : C × D ⥤ E) (_ : K.Monoidal),
      AdmitsFiniteAbelian k E ∧ IsRightExactBilinear k (curriedTensor E) ∧
      ∃ h : IsDeligneTensorProduct k (Functor.curry.obj K),
        letI := reverseBraiding C
        ∃ b : IsProdBraided K, letI := b.braided
          (restriction (Z := Center M) h).IsEquivalence := by
  obtain ⟨E, _, _, _, _, _, K, _, fin, he, h, b⟩ := exists_reversed hc hd
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    K, inferInstance, fin, he, h, b, (comparison hm h b he).1⟩

#print axioms finiteColimits_center
#print axioms exists_reversed
#print axioms comparison
