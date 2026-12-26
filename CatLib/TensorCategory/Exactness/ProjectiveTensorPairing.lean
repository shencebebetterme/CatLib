/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Projectives and one-sided duals in multiring categories -/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib

variable {C : Type*} [Category* C] [Abelian C]

variable (k : Type*) [Field k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MultiringCategory k C]

include k in
/-- EGNO 4.2.12. A single exact pairing supplies both projective tensor products. -/
theorem projective_tensor_of_pairing (X Y P : C) [ExactPairing X Y] [hp : Projective P] :
    Projective (P ⊗ X) ∧ Projective (Y ⊗ P) := by
  have : (tensorRight Y).PreservesEpimorphisms :=
    (tensorRight Y).preservesEpimorphisms_of_preserves_shortExact_right fun S h =>
      ⟨(MultiringCategory.exact_right (k := k) Y S h).exact,
        (MultiringCategory.exact_right (k := k) Y S h).epi_g⟩
  have : (tensorLeft X).PreservesEpimorphisms :=
    (tensorLeft X).preservesEpimorphisms_of_preserves_shortExact_right fun S h =>
      ⟨(MultiringCategory.exact_left (k := k) X S h).exact,
        (MultiringCategory.exact_left (k := k) X S h).epi_g⟩
  exact ⟨(tensorRightAdjunction X Y).map_projective P hp, (tensorLeftAdjunction X Y).map_projective P hp⟩

include k in
/-- EGNO 4.2.13. In a multiring category with the book's left duals, the tensor unit
is projective precisely when every object is a finite direct sum of simples. -/
theorem projective_unit_iff_semisimple [RightRigidCategory C] :
    Projective (𝟙_ C) ↔ ∀ X : C, IsFiniteSemisimple X := by
  constructor
  · intro h X
    have allP (Y : C) : Projective Y :=
      Projective.of_iso (λ_ Y) (projective_tensor_of_pairing k Y Yᘁ (𝟙_ C)).1
    apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) X)
    intro S hS _
    have := allP S.X₃
    exact ⟨hS.splittingOfProjective⟩
  · exact fun hs => projective_of_semisimple hs _

end CatLib
