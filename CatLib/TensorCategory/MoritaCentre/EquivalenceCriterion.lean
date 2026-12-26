/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A criterion for a monoidal functor out of a fusion category to be a tensor equivalence.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.TensorCategory.FaithfulOfFusion
public import CatLib.TensorCategory.FullOfUnit
public import CatLib.TensorCategory.Functor.Equivalence

@[expose] public section
/-! # Monoidal functors that are equivalences -/

universe w v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory.MoritaCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
open Functor.OplaxMonoidal

/-- A fully faithful functor out of an idempotent complete category through whose values every
object of the target splits off is essentially surjective. -/
theorem essSurj_of_retract {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    [IsIdempotentComplete D] (F : D ⥤ E) [F.Full] [F.Faithful]
    (h : ∀ X : E, ∃ (d : D) (i : X ⟶ F.obj d) (p : F.obj d ⟶ X), i ≫ p = 𝟙 X) : F.EssSurj where
  mem_essImage X := by
    obtain ⟨d, i, p, hip⟩ := h X
    obtain ⟨Y, ι, π, hι, hπ⟩ := IsIdempotentComplete.idempotents_split d (F.preimage (p ≫ i))
      (F.map_injective (by
        rw [F.map_comp, F.map_preimage, Category.assoc, reassoc_of% hip]))
    refine ⟨Y, ⟨{ hom := F.map ι ≫ p, inv := i ≫ F.map π, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
    · rw [Category.assoc, ← Category.assoc p, ← F.map_preimage (p ≫ i), ← hπ, F.map_comp,
        Category.assoc, ← F.map_comp_assoc, hι, F.map_id, Category.id_comp, ← F.map_comp, hι,
        F.map_id]
    · rw [Category.assoc, ← F.map_comp_assoc, hπ, F.map_preimage, Category.assoc,
        reassoc_of% hip, hip]

variable (k : Type w) [Field k] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] [F.Additive] [F.Linear k]

end CatLib.TensorCategory.MoritaCentre
