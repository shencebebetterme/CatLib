/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:19:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Tensoring projectives in a possibly nonrigid target -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Etingof–Gelaki, Lemma 2.8. Two adjoints on either side suffice.
The ambient monoidal category need not be rigid or abelian. -/
theorem projective_tensor_of_pairings (L₂ L X R R₂ : D)
    [ExactPairing L₂ L] [ExactPairing L X] [ExactPairing X R] [ExactPairing R R₂]
    (Q : D) [h : Projective Q] : Projective (X ⊗ Q) ∧ Projective (Q ⊗ X) := by
  let := (tensorLeftAdjunction L₂ L).isLeftAdjoint
  let := (tensorRightAdjunction R R₂).isLeftAdjoint
  exact ⟨(tensorLeftAdjunction L X).map_projective Q h,
    (tensorRightAdjunction X R).map_projective Q h⟩

/-- The case of the images of a rigid category under the functor (5).
This also applies to separable Frobenius monoidal functors. -/
theorem projective_tensor_image [RigidCategory C] (F : C ⥤ D) [F.LaxMonoidal]
    [F.OplaxMonoidal] [IsSeparableFrobenius F] (X : C) (Q : D) [Projective Q] :
    Projective (F.obj X ⊗ Q) ∧ Projective (Q ⊗ F.obj X) := by
  let := mapExactPairing F (ᘁ(ᘁX)) (ᘁX)
  let := mapExactPairing F (ᘁX) X
  let := mapExactPairing F X (Xᘁ)
  let := mapExactPairing F (Xᘁ) ((Xᘁ)ᘁ)
  exact projective_tensor_of_pairings (F.obj (ᘁ(ᘁX))) (F.obj (ᘁX)) (F.obj X)
    (F.obj (Xᘁ)) (F.obj ((Xᘁ)ᘁ)) Q

end CatLib
