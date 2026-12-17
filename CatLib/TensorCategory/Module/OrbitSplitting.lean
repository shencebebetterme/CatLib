/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:31:03 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SeparatedImages
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.TensorCategory.Module.OrbitSupport

/-! # Splitting off any union of simple orbits (EGNO 7.6.7)

The projective over a simple can be taken to be the translate by any
projective over the unit. It stays in the same orbit. We group these
presentations into two blocks and pass to the images in the quotient.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    {S T : Set (SimpleClass M)}

include k in
/-- No nonzero finite-length object can be supported in two disjoint sets. -/
theorem simpleSupportIn_disjoint [LocallyFinite k M] (d : Disjoint S T) (X : M)
    (a : simpleSupportIn S X) (b : simpleSupportIn T X) : IsZero X := by
  by_contra nz
  obtain ⟨i, p, ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple nz
  have sub : IsSubquotientOf i.rep X := ⟨_, 𝟙 _, p, inferInstance, ep⟩
  exact Set.disjoint_left.mp d (a i sub) (b i sub)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalLeftAction C M] [Abelian C] [Linear k C] [EnoughProjectives C]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

include k h

/-- Symmetry of reachability implies stability of the complement. -/
theorem IsActionStableSet.compl (hs : IsActionStableSet C S) : IsActionStableSet C Sᶜ :=
  fun _ _ hi ij hj => hi (hs hj (ij.symm k h))

/-- Each simple admits a projective presentation in its own block. -/
theorem IsActionStableSet.simple_presentation (hs : IsActionStableSet C S)
    (U : M) [Simple U] (hu : SimpleClass.of U ∈ S) :
    ∃ p : ProjectivePresentation U, simpleSupportIn S p.p := by
  let P := Projective.over (𝟙_ C)
  let p : ProjectivePresentation U := {
    p := P ⊙ₗ U
    projective := h P inferInstance U
    f := (actionRight C U).map (Projective.π (𝟙_ C)) ≫ (λₗ[C] U).hom
    epi := epi_comp ((actionRight C U).map (Projective.π (𝟙_ C))) _ }
  have rep := (simpleSupportIn_rep_iff S (SimpleClass.of U)).mpr hu
  exact ⟨p, hs.isModuleSubcategory k P U
    ((simpleSupportIn S).prop_of_iso (SimpleClass.repOfIso U) rep)⟩

/-- An object splits as a sum supported in a union of orbits and its complement. -/
theorem IsActionStableSet.split (hs : IsActionStableSet C S) (X : M) :
    ∃ A B : M, simpleSupportIn S A ∧ simpleSupportIn Sᶜ B ∧ Nonempty (X ≅ A ⊞ B) := by
  have p : HasSeparatedPresentation (simpleSupportIn S) (simpleSupportIn Sᶜ) X := by
    apply HasFiniteLength.separatedPresentation _ _ _ (LocallyFinite.finite_length (k := k) X)
    intro U su
    by_cases hu : SimpleClass.of U ∈ S
    · obtain ⟨q, hq⟩ := hs.simple_presentation k h U hu
      exact ⟨q, .inl hq⟩
    · obtain ⟨q, hq⟩ := (hs.compl k h).simple_presentation k h U hu
      exact ⟨q, .inr hq⟩
  exact p.split (simpleSupportIn_disjoint k disjoint_compl_right)

/-- The factors of an indecomposable object cannot straddle a union of orbits. -/
theorem IsActionStableSet.support_of_indecomposable (hs : IsActionStableSet C S)
    {X : M} (hx : Indecomposable X) :
    simpleSupportIn S X ∨ simpleSupportIn Sᶜ X := by
  obtain ⟨A, B, a, b, ⟨e⟩⟩ := hs.split k h X
  rcases hx.2 A B e with z | z
  · exact .inr ((simpleSupportIn Sᶜ).prop_of_iso e.symm
      ((simpleSupportIn Sᶜ).prop_biprod ((simpleSupportIn Sᶜ).prop_of_isZero z) b))
  · exact .inl ((simpleSupportIn S).prop_of_iso e.symm
      ((simpleSupportIn S).prop_biprod a ((simpleSupportIn S).prop_of_isZero z)))

end CatLib
