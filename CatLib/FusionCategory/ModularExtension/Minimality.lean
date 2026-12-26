/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 04:21:38 +08:00
-/
module
public import CatLib.FusionCategory.MugerCenterEmbedding

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger

/-! # Minimality of a marked braided extension -/

@[expose] public section
namespace CatLib.LinearBraidedEmbedding
open CategoryTheory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- The marked copy of the source is precisely the centralizer in the target of
the image of its Müger center. Nondegeneracy of the ambient category is separate. -/
abbrev IsMinimal (i : LinearBraidedEmbedding k C D) : Prop :=
  braidedCentralizer ((mugerCenter C).map i.F) = i.F.essImage

end CatLib.LinearBraidedEmbedding

namespace CatLib.MugerCenterEmbedding
open CategoryTheory
variable {k : Type*} [Field k] {E : Type*} [Category* E] [MonoidalCategory E]
    [BraidedCategory E] [Preadditive E] [Linear k E] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    (s : MugerCenterEmbedding k E C) (i : LinearBraidedEmbedding k C D)

/-- The marked base and the whole Müger center have the same image. -/
theorem map_mugerCenter :
    (CatLib.mugerCenter C).map i.F = (s.F ⋙ i.F).essImage := by
  rw [← s.essImage_eq]
  funext W
  apply propext
  constructor
  · rintro ⟨Y, ⟨V, ⟨e⟩⟩, ⟨f⟩⟩
    exact ⟨V, ⟨i.F.mapIso e ≪≫ f⟩⟩
  · rintro ⟨V, h⟩
    exact ⟨s.F.obj V, s.F.obj_mem_essImage V, h⟩

/-- Test minimality by centralizing the image of the base. -/
theorem minimal_iff : i.IsMinimal ↔
    ∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W := by
  rw [LinearBraidedEmbedding.IsMinimal, map_mugerCenter s i]
  exact ⟨fun h W => h ▸ FusionImage.centralizer_essImage (s.F ⋙ i.F) W, fun h =>
    funext fun W => propext ((FusionImage.centralizer_essImage _ W).trans (h W).symm)⟩

/-- Test the complementary centralizer condition on objects of the source. -/
theorem centralizerImage
    (h : CatLib.braidedCentralizer i.F.essImage = (CatLib.mugerCenter C).map i.F) (W : D) :
    (s.F ⋙ i.F).essImage W ↔ ∀ V, Centralizes (i.F.obj V) W := by
  rw [← map_mugerCenter, ← h]
  exact FusionImage.centralizer_essImage i.F W


end CatLib.MugerCenterEmbedding
