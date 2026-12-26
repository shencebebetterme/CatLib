/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.FusionCategory.ModularExtension.EquivalentExtension

@[expose] public section
/-! # Equivalence of extensions: first properties -/

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

namespace IsEquivalentExtension

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v₄} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P]

/-- Every extension is equivalent to itself. -/
theorem refl (ι : B ⥤ M) [ι.Braided] : IsEquivalentExtension ι ι :=
  ⟨𝟭 M, inferInstance, inferInstance, inferInstance, inferInstance, ι.rightUnitor,
    inferInstance⟩

/-- Two braided functors into the same category that are isomorphic by a monoidal natural
isomorphism are equivalent extensions: the equivalence is the identity functor. -/
theorem of_iso {ι ι' : B ⥤ M} [ι.Braided] [ι'.Braided] (e : ι ≅ ι')
    [NatTrans.IsMonoidal e.hom] : IsEquivalentExtension ι ι' :=
  ⟨𝟭 M, inferInstance, inferInstance, inferInstance, inferInstance, ι.rightUnitor ≪≫ e, by
    change NatTrans.IsMonoidal (ι.rightUnitor.hom ≫ e.hom)
    infer_instance⟩

/-- An extension `(M, ι)` followed by a linear braided equivalence `F : M ⥤ N` is an
extension `(N, ι ⋙ F)` equivalent to it. -/
theorem comp_equivalence (ι : B ⥤ M) [ι.Braided] (F : M ⥤ N) [F.Braided] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] : IsEquivalentExtension ι (ι ⋙ F) :=
  ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, Iso.refl _, by
    change NatTrans.IsMonoidal (𝟙 (ι ⋙ F))
    infer_instance⟩

/-- Equivalence of extensions is transitive. -/
theorem trans {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided] {ι'' : B ⥤ P} [ι''.Braided]
    (h₁ : IsEquivalentExtension ι ι') (h₂ : IsEquivalentExtension ι' ι'') :
    IsEquivalentExtension ι ι'' := by
  obtain ⟨F, _, _, _, _, e, he⟩ := h₁
  obtain ⟨G, _, _, _, _, e', he'⟩ := h₂
  refine ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance,
    (Functor.associator ι F G).symm ≪≫ Functor.isoWhiskerRight e G ≪≫ e', ?_⟩
  have : NatTrans.IsMonoidal (Functor.whiskerRight e.hom G) := inferInstance
  change NatTrans.IsMonoidal ((Functor.associator ι F G).inv ≫
    Functor.whiskerRight e.hom G ≫ e'.hom)
  infer_instance

/-- Equivalence of extensions is symmetric: the inverse of a linear braided equivalence is
one, and carries the second embedding back to the first. -/
theorem symm {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : IsEquivalentExtension ι' ι := by
  obtain ⟨F, hF, hEq, hAdd, hLin, e, he⟩ := h
  let a : M ≌ N := F.asEquivalence
  let _ : a.functor.Braided := hF
  let _ : a.inverse.Braided := CatLib.inverseBraided a
  have : a.functor.Additive := hAdd
  have : a.functor.Linear ℂ := hLin
  have : a.IsMonoidal := isMonoidal_inverseMonoidal a
  have hu : NatTrans.IsMonoidal a.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal a.unit)
  have hu' : NatTrans.IsMonoidal a.unitIso.inv := inferInstance
  let e₀ : ι ⋙ a.functor ≅ ι' := e
  have he₀ : NatTrans.IsMonoidal e₀.hom := he
  have he₁ : NatTrans.IsMonoidal e₀.inv := inferInstance
  refine ⟨a.inverse, inferInstance, inferInstance, inferInstance, inferInstance,
    Functor.isoWhiskerRight e₀.symm a.inverse ≪≫ Functor.associator ι a.functor a.inverse ≪≫
      Functor.isoWhiskerLeft ι a.unitIso.symm ≪≫ ι.rightUnitor, ?_⟩
  have h1 : NatTrans.IsMonoidal (Functor.whiskerRight e₀.inv a.inverse) := inferInstance
  have h2 : NatTrans.IsMonoidal (Functor.whiskerLeft ι a.unitIso.inv) := inferInstance
  change NatTrans.IsMonoidal (Functor.whiskerRight e₀.inv a.inverse ≫
    (Functor.associator ι a.functor a.inverse).hom ≫ Functor.whiskerLeft ι a.unitIso.inv ≫
      ι.rightUnitor.hom)
  infer_instance

end General

end IsEquivalentExtension

end CatLib.TensorCategory
