/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:54:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import CatLib.TensorCategory.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Existence of the central end in a finite multitensor category

For EGNO 7.13.8, the end at `V` represents the natural transformations
from `A ⊗ −` to `− ⊗ V` as `A` varies. Evaluation at a projective generator
embeds this space into a single finite-dimensional morphism space.
The representability theorem for right exact functors with finite source
therefore applies even though the entire functor category need not be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Natural transformations out of a right exact additive functor are
finite dimensional if the morphism space at one finite-sum generator is. -/
theorem TensorPresentation.finiteDimensional_natTrans_of_generator (k : Type*) [Field k]
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] [Linear k D]
    (P : C) (gen : GeneratesByFiniteSums P) (F G : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] [FiniteDimensional k (F.obj P ⟶ G.obj P)] :
    FiniteDimensional k (F ⟶ G) := by
  let ev : (F ⟶ G) →ₗ[k] (F.obj P ⟶ G.obj P) :=
    { toFun a := a.app P
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective ev fun _ _ e => natTrans_ext P gen e

namespace CentralEnd

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]

/-- The presheaf `A ↦ Nat(A ⊗ −, G)` is representable for every endofunctor `G`.
Only the source functors of the transformations need to be right exact. -/
theorem representable (G : C ⥤ C) :
    ∃ E : C, Nonempty (((tensoringLeft C).op ⋙ yoneda.obj G).RepresentableBy E) := by
  obtain ⟨P, proj, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  have gen : GeneratesByFiniteSums P := fun X =>
    ⟨_, _, FiniteRightAdjoint.epi_basisDesc k P X sep⟩
  let : FiniteDimensional k ((tensoringLeft C).obj P ⟶ G) :=
    TensorPresentation.finiteDimensional_natTrans_of_generator k P gen (tensorLeft P) G
  let : (tensoringLeft C).Linear k := {
    map_smul f r := NatTrans.ext (funext fun X => (tensorRight X).map_smul r f) }
  let : PreservesFiniteColimits (tensoringLeft C) :=
    preservesFiniteColimits_of_evaluation _ fun X =>
      inferInstanceAs (PreservesFiniteColimits (tensorRight X))
  exact FiniteRightAdjoint.representable_of_separator k (tensoringLeft C) P sep G

/-- The universal family `ev_X : E ⊗ X ⟶ X ⊗ V` and its end property.
This construction uses no semisimplicity or restriction on the universes. -/
theorem exists_end (V : C) :
    ∃ (E : C) (ev : tensorLeft E ⟶ tensorRight V),
      ∀ A : C, Function.Bijective (fun f : A ⟶ E => (tensoringLeft C).map f ≫ ev) := by
  obtain ⟨E, ⟨h⟩⟩ := representable k (tensorRight V)
  refine ⟨E, h.homEquiv (𝟙 E), fun A => ?_⟩
  have eq : (fun f : A ⟶ E => (tensoringLeft C).map f ≫ h.homEquiv (𝟙 E)) =
      (fun f : A ⟶ E => h.homEquiv f) :=
    funext fun f => (h.homEquiv_eq f).symm
  rw [eq]
  exact h.homEquiv.bijective

end CentralEnd
end CatLib
