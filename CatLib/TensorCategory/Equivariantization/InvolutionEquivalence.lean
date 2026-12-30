/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:44:40 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.ActionComparison
public import CatLib.FusionCategory.Grading.PrimePower
public import CatLib.GroupTheory.CyclicTwo

/-! # Comparing tensor involutions on categories with trivial universal grading -/

@[expose] public section
namespace CatLib
open CategoryTheory CategoricalGroupAction TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)]
    [Subsingleton (fusionUniversalGradingGroup k C)]

/-- The intertwining isomorphisms need only be supplied one at a time. -/
theorem TensorCategory.IsEquivariantlyEquivalent.of_trivial_grading {G : Type*} [Group G]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    [TensorGroupAction k G C] [TensorGroupAction k G D]
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k]
    (h : ∀ g : G, MonoidallyIsomorphic (E.functor ⋙ act D g) (act C g ⋙ E.functor)) :
    IsEquivariantlyEquivalent k G C D := by
  let : Subsingleton (TensorIdentityAut C) :=
    ⟨fun x y => (FusionGrading.identityAut_eq_one_of_subsingleton k C x).trans
      (FusionGrading.identityAut_eq_one_of_subsingleton k C y).symm⟩
  exact IsEquivariantlyEquivalent.of_actions k E h

namespace CyclicTwo
variable [CategoricalGroupAction Two C] [CategoricalGroupAction Two D]
    [TensorGroupAction k Two C] [TensorGroupAction k Two D]

/-- A monoidal identification of the two involutions along the given
equivalence suffices, without a separate check of their square. -/
theorem equivariantly_equivalent_of_flip
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k]
    (h : MonoidallyIsomorphic (E.functor ⋙ act D flip) (act C flip ⋙ E.functor)) :
    IsEquivariantlyEquivalent k Two C D := by
  apply IsEquivariantlyEquivalent.of_trivial_grading E
  intro g
  rcases cases g with rfl | rfl
  · have a : MonoidallyIsomorphic (act D (1 : Two)) (𝟭 D) := ⟨oneIso Two D, inferInstance⟩
    have b : MonoidallyIsomorphic (act C (1 : Two)) (𝟭 C) := ⟨oneIso Two C, inferInstance⟩
    have m : MonoidallyIsomorphic (𝟭 C ⋙ E.functor) E.functor :=
      ⟨E.functor.leftUnitor, inferInstance⟩
    exact (a.whiskerLeft _).trans ((MonoidallyIsomorphic.rightUnitor _).trans
      (m.symm.trans (b.symm.whiskerRight _)))
  · exact h

/-- For a tensor involution on a category with trivial universal grading,
the generator comparison detects the full equivariant equivalence. -/
theorem equivariantly_equivalent_iff_flip :
    IsEquivariantlyEquivalent k Two C D ↔
      ∃ (E : C ≌ D) (_ : E.functor.Monoidal), E.functor.Linear k ∧
        MonoidallyIsomorphic (E.functor ⋙ act D flip) (act C flip ⋙ E.functor) := by
  constructor
  · intro t
    obtain ⟨E,m,l,h⟩ := t.actions
    exact ⟨E,m,l,h flip⟩
  · rintro ⟨E,m,l,h⟩
    exact equivariantly_equivalent_of_flip E h

theorem tensor_equivalent_of_flip (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k]
    (h : MonoidallyIsomorphic (E.functor ⋙ act D flip) (act C flip ⋙ E.functor)) :
    IsTensorEquivalent k (EquivariantObject Two C) (EquivariantObject Two D) :=
  (equivariantly_equivalent_of_flip E h).equivariantization

end CyclicTwo
end CatLib
