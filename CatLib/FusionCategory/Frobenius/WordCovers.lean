/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:59:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Representing
public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.CategoryTheory.Abelian.DelignePresentation
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Word covers in the enveloping category

Every finite-length object in a Deligne product is a quotient of a
single exterior pair. Central induction supplies a split cover of each
factor, so every object in the fusion target is a retract of an exterior
pair of central words. No closure of the word predicate under isomorphisms
or direct sums is needed.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k]
    {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E)
local notation "J" => T.tensor.obj

/-- The two counit sections exhibit each exterior pair as a retract of
an exterior pair of underlying central objects. -/
theorem exists_central_pair_retract (A B : C) :
    ∃ Y Z : Center C, ∃ q : (J).obj (Y.1, mop Z.1) ⟶ (J).obj (A, mop B),
      ∃ i : (J).obj (A, mop B) ⟶ (J).obj (Y.1, mop Z.1), i ≫ q = 𝟙 _ := by
  let := SimpleClass.fintype k C
  refine ⟨centralInductionObj k A, centralInductionObj k B,
    (J).map (endCounit k A ×ₘ (endCounit k B).mop),
    (J).map (endCounitSection k A ×ₘ (endCounitSection k B).mop), ?_⟩
  rw [← Functor.map_comp]
  change (J).map ((endCounitSection k A ≫ endCounit k A) ×ₘ
    (endCounitSection k B ≫ endCounit k B).mop) = _
  rw [endCounitSection_counit, endCounitSection_counit]
  exact (J).map_id _

/-- Dominance in retraction form for the product of the two center forgetful functors. -/
theorem exists_central_retract (X : E) :
    ∃ Y Z : Center C, ∃ q : (J).obj (Y.1, mop Z.1) ⟶ X,
      ∃ i : X ⟶ (J).obj (Y.1, mop Z.1), i ≫ q = 𝟙 X := by
  obtain ⟨⟨A, B⟩, f, hf⟩ :=
    T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) X)
  obtain ⟨Y, Z, q, i, hi⟩ := exists_central_pair_retract k T A (unmop B)
  let : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  refine ⟨Y, Z, q ≫ f, Projective.factorThru (𝟙 X) f ≫ i, ?_⟩
  rw [Category.assoc, ← Category.assoc i, hi, Category.id_comp, Projective.factorThru_comp]

variable (Word : E → Prop)
    (h : ∀ A B : Center C, Word (T.tensor.obj.obj (A.1, mop B.1)))
include T h

/-- An arbitrary object admits a split quotient from a word. -/
theorem exists_word_retract (X : E) :
    ∃ W, Word W ∧ ∃ q : W ⟶ X, ∃ i : X ⟶ W, i ≫ q = 𝟙 X := by
  obtain ⟨Y, Z, q, i, hi⟩ := exists_central_retract k T X
  exact ⟨_, h Y Z, q, i, hi⟩

/-- The auxiliary word, quotient and section needed for the diagonal trace. -/
theorem exists_diagonal_word_retract [Fintype (SimpleClass C)] :
    ∃ W, Word W ∧ ∃ q : W ⟶ DiagonalObject.obj k T,
      ∃ i : DiagonalObject.obj k T ⟶ W, i ≫ q = 𝟙 _ :=
  exists_word_retract k T Word h _

/-- Simultaneous word covers of the simple multiplicity labels used in §7. -/
theorem exists_simple_word_covers :
    ∃ D : SimpleClass E → E, (∀ j, Word (D j)) ∧
      ∃ u : ∀ j, D j ⟶ j.rep, ∀ j, Epi (u j) := by
  choose D hD u i hi using fun j : SimpleClass E => exists_word_retract k T Word h j.rep
  exact ⟨D, hD, u, fun j => epi_of_epi_fac (hi j)⟩

end CatLib.Frobenius
