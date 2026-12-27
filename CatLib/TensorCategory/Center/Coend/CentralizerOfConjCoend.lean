/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A family of conjugation coends gives a centralizer.
-/
public import CatLib.TensorCategory.Center.Monad.Centralizer
public import CatLib.TensorCategory.Center.Coend.Unbend

@[expose] public section
/-!
# Centralizers from conjugation coends

In a monoidal category with right duals a conjugation coend of every object gives a coend of
`(X, Y) ↦ (Xᘁ ⊗ V) ⊗ Y` for every `V`, hence a centralizer.
-/

open CategoryTheory MonoidalCategory Limits Opposite

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (K : ∀ V : C, ConjCoend V)

/-- The cowedge of the universal family of a conjugation coend. -/
noncomputable def unbendCowedge (V : C) : Cowedge (conjBifunctor V) :=
  Cowedge.precomp (conjugationIso V).hom (K V).toUniversal.cowedge

/-- The cowedge of a conjugation coend is a coend. -/
noncomputable def isColimitUnbendCowedge (V : C) : IsColimit (unbendCowedge K V) :=
  Cowedge.isColimitPrecomp (conjugationIso V) _ (K V).toUniversal.isColimit

/-- The cowedge of the universal family of a conjugation coend is universal. -/
theorem existsUnique_unbendCowedge_comp (V : C) (s : Cowedge (conjBifunctor V)) :
    ∃! h : (unbendCowedge K V).pt ⟶ s.pt, ∀ Y, (unbendCowedge K V).π Y ≫ h = s.π Y :=
  Cowedge.existsUnique_desc (isColimitUnbendCowedge K V) s

/-- A centralizer from a family of conjugation coends. -/
noncomputable def centralizerOfConjCoend : Centralizer C where
  cowedge := unbendCowedge K
  isColimit := isColimitUnbendCowedge K

end CategoryTheory.CentralMonad
