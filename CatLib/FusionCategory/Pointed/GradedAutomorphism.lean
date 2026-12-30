/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:55:26 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.TensorEquivalence
public import CatLib.GroupTheory.AssociatorNormalization

/-! # The third cohomology class of a marked pointed category

Choose normalized associators without changing any simple labels.
A linear tensor autoequivalence fixes this class under its permutation
of the labels, even when the scalar field and morphisms of the category
lie in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {G : Type u} [Group G]

/-- Reconstruction with normalized associator and the specified labels. -/
theorem TensorCategory.IsGroupOfSimples.normalizedGradedEquivalence (k : Type u)
    [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]
    {x : G → D} (hx : IsGroupOfSimples x) :
    ∃ (ω : G → G → G → kˣ) (h : IsAssociatorCocycle ω) (_ : IsNormalizedAssociator ω)
      (F : TwistedGradedVec ω h ⥤ D) (_ : F.Monoidal), F.Additive ∧ F.Linear k ∧
      F.IsEquivalence ∧ ∀ g, Nonempty (F.obj (GradedVec.line k g) ≅ x g) := by
  obtain ⟨ω,h,F,m,add,lin,eq,t⟩ := hx.gradedEquivalence k
  obtain ⟨η,d,n,c⟩ := h.exists_normalized
  obtain ⟨R,rl,⟨rm⟩,r⟩ := (TwistedGradedVec.equivalent_preserving_lines_iff d h).mpr
    ((h.cohomologyClass_eq_iff d).mpr c).symm
  let := Functor.additive_of_preserves_binary_products R.functor
  exact ⟨η,d,n,R.functor ⋙ F,inferInstance,inferInstance,inferInstance,inferInstance,
    fun a => ⟨F.mapIso (r a).some ≪≫ (t a).some⟩⟩

variable {k : Type u} [Field k] {D : Type*} [Category* D] [FusionCategory k D] {x : G → D}

/-- An automorphism of a pointed category preserves the associator class
in any marked graded presentation. -/
theorem TwistedGradedVec.class_fixed {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
    (F : TwistedGradedVec ω h ⥤ D) [F.Monoidal] [F.Linear k] [F.IsEquivalence]
    (marks : ∀ a, Nonempty (F.obj (GradedVec.line k a) ≅ x a))
    (A : D ⥤ D) [A.Monoidal] [A.Linear k] [A.IsEquivalence]
    (e : G ≃* G) (move : ∀ a, Nonempty (A.obj (x a) ≅ x (e a))) :
    h.cohomologyClass = (h.comap e.toMonoidHom).cohomologyClass := by
  let E := F.asEquivalence
  let : E.functor.Monoidal := (inferInstance : F.Monoidal)
  let : E.functor.Linear k := (inferInstance : F.Linear k)
  let := E.inverseMonoidal
  let := CategoryTheory.Equivalence.inverseLinear k E
  let R := TwistedGradedVec.regrade e h
  let J := F ⋙ A ⋙ E.inverse ⋙ R.functor
  apply (TwistedGradedVec.equivalent_preserving_lines_iff h _).mp
  refine ⟨J.asEquivalence,(inferInstance : J.Linear k),⟨(inferInstance : J.Monoidal)⟩,fun a => ?_⟩
  let t := A.mapIso (marks a).some ≪≫ (move a).some ≪≫ (marks (e a)).some.symm
  exact ⟨R.functor.mapIso (E.inverse.mapIso t ≪≫
    E.unitIso.symm.app (GradedVec.line k (e a))) ≪≫
      TwistedGradedVec.regradeLine e h a⟩

end CatLib
