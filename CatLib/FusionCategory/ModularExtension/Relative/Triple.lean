/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.Frame

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Central triples -/

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₀ v₁ v₂ v₃ v₄ v u₀ u₁ u₂ u₃ u₄ u₅ u₆

namespace CategoryTheory.Functor.MonoidallyIso

/-- A monoidal isomorphism between `K ⋙ G` and `K'`, followed by two functors. -/
theorem comp_comp {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {X : Type u₂}
    [Category.{v₂} X] [MonoidalCategory X] {Y : Type u₃} [Category.{v₃} Y] [MonoidalCategory Y]
    {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D] {F : Type u₅} [Category.{v} F]
    [MonoidalCategory F] {K : B ⥤ X} [K.LaxMonoidal] {G : X ⥤ Y} [G.LaxMonoidal] {K' : B ⥤ Y}
    [K'.LaxMonoidal] (h : MonoidallyIso (K ⋙ G) K') (x : Y ⥤ D) [x.LaxMonoidal] (U : D ⥤ F)
    [U.LaxMonoidal] : MonoidallyIso (K ⋙ (G ⋙ x) ⋙ U) (K' ⋙ x ⋙ U) :=
  ((assoc G x U).comp_left K).trans ((assoc K G (x ⋙ U)).symm.trans (h.comp_right (x ⋙ U)))

end CategoryTheory.Functor.MonoidallyIso

namespace CatLib.TensorCategory

/-- A full embedding followed by a central embedding is a central embedding. -/
theorem IsCentralEmbedding.comp {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M]
    {M' : Type u₃} [Category.{v} M'] [Preadditive M'] [Linear ℂ M'] {F : Type u₅} [Category.{v} F]
    [Preadditive F] [Linear ℂ F] [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear ℂ F]
    {x : M ⥤ Center F} (h : IsCentralEmbedding x) (G : M' ⥤ M) [G.Additive] [G.Linear ℂ]
    [G.Full] [G.Faithful] : IsCentralEmbedding (G ⋙ x) := by
  obtain ⟨_, _, _, _⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstanceAs (G ⋙ x ⋙ Center.forget F).Full,
    inferInstanceAs (G ⋙ x ⋙ Center.forget F).Faithful⟩

variable {E : Type u₀} [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [AdmitsFusion ℂ E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [AdmitsFusion ℂ F]

/-- The central embeddings `a`, `b` and `z` form a **central triple** of the extensions `(M, ι)`,
`(N, κ)` and `(Z, j)`. -/
structure IsCentralTriple (η : E ⥤ C) [η.Braided] (ι : C ⥤ M) [ι.Braided] (κ : E ⥤ N) [κ.Braided]
    (j : C ⥤ Z) [j.Braided] (a : M ⥤ Center F) [a.Braided] (b : N ⥤ Center F)
    [b.Braided] (z : RevBraided Z ⥤ Center F) [z.Braided] : Prop where
  isCentralEmbedding_left : IsCentralEmbedding a
  isCentralEmbedding_right : IsCentralEmbedding b
  isCentralEmbedding_rev : IsCentralEmbedding z
  centralize_left_right : ∀ X Y, Centralizes (a.obj X) (b.obj Y)
  centralize_left_rev : ∀ X Y, Centralizes (a.obj X) (z.obj Y)
  centralize_right_rev : ∀ X Y, Centralizes (b.obj X) (z.obj Y)
  monoidallyIso_rev : MonoidallyIso (ι ⋙ a ⋙ Center.forget F)
    (RevBraided.toRev j ⋙ z ⋙ Center.forget F)
  monoidallyIso_right : MonoidallyIso (η ⋙ ι ⋙ a ⋙ Center.forget F)
    (κ ⋙ b ⋙ Center.forget F)
  FPdimCat_eq : fusionGlobalFPDim (C := F) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ ^ 2

namespace IsCentralTriple

variable {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] {κ : E ⥤ N} [κ.Braided] {j : C ⥤ Z}
  [j.Braided] {a : M ⥤ Center F} [a.Braided] {b : N ⥤ Center F} [b.Braided]
  {z : RevBraided Z ⥤ Center F} [z.Braided]

section Transport

variable {M' : Type u₆} [Category.{v} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M']
  [BraidedCategory M']

/-- The first extension of a central triple may be replaced by an equivalent one. -/
theorem exists_left (h : IsCentralTriple η ι κ j a b z) {ι' : C ⥤ M'} [ι'.Braided]
    (e : LinearBraidedEquivalence.Over ℂ ι' ι) :
    ∃ (a' : M' ⥤ Center F) (_ : a'.Braided), IsCentralTriple η ι' κ j a' b z := by
  obtain ⟨G, _, _, _, _, t, ht⟩ := LinearBraidedEquivalence.Over.iff_exists_functor.mp e
  have h₁ := MonoidallyIso.comp_comp ⟨t, ht⟩ a (Center.forget F)
  exact ⟨G ⋙ a, inferInstance, h.isCentralEmbedding_left.comp G, h.isCentralEmbedding_right,
    h.isCentralEmbedding_rev, fun _ _ => h.centralize_left_right _ _,
    fun _ _ => h.centralize_left_rev _ _, h.centralize_right_rev, h₁.trans h.monoidallyIso_rev,
    (h₁.comp_left η).trans h.monoidallyIso_right, h.FPdimCat_eq⟩

/-- The second extension of a central triple may be replaced by an equivalent one. -/
theorem exists_right (h : IsCentralTriple η ι κ j a b z) {κ' : E ⥤ M'} [κ'.Braided]
    (e : LinearBraidedEquivalence.Over ℂ κ' κ) :
    ∃ (b' : M' ⥤ Center F) (_ : b'.Braided), IsCentralTriple η ι κ' j a b' z := by
  obtain ⟨G, _, _, _, _, t, ht⟩ := LinearBraidedEquivalence.Over.iff_exists_functor.mp e
  have h₁ := MonoidallyIso.comp_comp ⟨t, ht⟩ b (Center.forget F)
  exact ⟨G ⋙ b, inferInstance, h.isCentralEmbedding_left, h.isCentralEmbedding_right.comp G,
    h.isCentralEmbedding_rev, fun _ _ => h.centralize_left_right _ _, h.centralize_left_rev,
    fun _ _ => h.centralize_right_rev _ _, h.monoidallyIso_rev,
    h.monoidallyIso_right.trans h₁.symm, h.FPdimCat_eq⟩

/-- The third extension of a central triple may be replaced by an equivalent one. -/
theorem exists_rev (h : IsCentralTriple η ι κ j a b z) {j' : C ⥤ M'} [j'.Braided]
    (e : LinearBraidedEquivalence.Over ℂ j' j) :
    ∃ (z' : RevBraided M' ⥤ Center F) (_ : z'.Braided),
      IsCentralTriple η ι κ j' a b z' := by
  obtain ⟨G, _, _, _, _, t, ht⟩ := LinearBraidedEquivalence.Over.iff_exists_functor.mp e
  have h₀ : MonoidallyIso (RevBraided.toRev j' ⋙ RevBraided.map G) (RevBraided.toRev j) := ⟨t, ht⟩
  have h₁ := h₀.comp_comp z (Center.forget F)
  have : (RevBraided.map G).Full := inferInstanceAs G.Full
  have : (RevBraided.map G).Faithful := inferInstanceAs G.Faithful
  exact ⟨RevBraided.map G ⋙ z, inferInstance, h.isCentralEmbedding_left, h.isCentralEmbedding_right,
    h.isCentralEmbedding_rev.comp (RevBraided.map G), h.centralize_left_right,
    fun _ _ => h.centralize_left_rev _ _, fun _ _ => h.centralize_right_rev _ _,
    h.monoidallyIso_rev.trans h₁.symm, h.monoidallyIso_right, h.FPdimCat_eq⟩

end Transport

end IsCentralTriple

end CatLib.TensorCategory
