/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:06:09 +08:00
-/
module

public import CatLib.QuantumTopology.SuperVec
public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.ModularExtension.Basic

/-! # Comparing minimality for a fixed embedding

The image of the given super center is the image of the whole Müger
center. The two centralizer conditions therefore compare the same objects,
with one condition in each direction.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] (s : SuperCenter ℂ C) (i : LinearBraidedEmbedding ℂ C D)

theorem map_mugerCenter :
    (CatLib.TensorCategory.mugerCenter C).map i.F = (s.F ⋙ i.F).essImage := by
  funext W
  apply propext
  constructor
  · rintro ⟨V,h,⟨e⟩⟩
    obtain ⟨X,⟨t⟩⟩ := (s.transparent _).mpr ((mugerCenter_iff _).mp h)
    exact ⟨X,⟨i.F.mapIso t ≪≫ e⟩⟩
  · rintro ⟨V,e⟩
    exact ⟨s.F.obj V, (mugerCenter_iff _).mpr
      ((s.transparent _).mp (s.F.obj_mem_essImage V)), e⟩

theorem minimal_iff (nd : IsMugerNondegenerate D) :
    CatLib.TensorCategory.IsMinimalExtension i.F ↔
      ∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W := by
  have eq : CatLib.TensorCategory.centralizer ((CatLib.TensorCategory.mugerCenter C).map i.F) = i.F.essImage ↔
      ∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W := by
    rw [map_mugerCenter s i]
    change braidedCentralizer (s.F ⋙ i.F).essImage = i.F.essImage ↔ _
    exact ⟨fun h W => h ▸ FusionImage.centralizer_essImage (s.F ⋙ i.F) W, fun h =>
      funext fun W => propext ((FusionImage.centralizer_essImage _ W).trans (h W).symm)⟩
  exact ⟨fun h => eq.mp h.centralizer_map_mugerCenter, fun h =>
    ⟨AdmitsFusion.ofExisting ℂ D, trivialMuger_iff.mpr nd, i.additive, i.linear, i.ff.full, i.ff.faithful,
      eq.mpr h⟩⟩

/-- The complementary centralizer identifies the copy of sVec inside the target. -/
theorem centralizerImage
    (h : CatLib.TensorCategory.centralizer i.F.essImage = (CatLib.TensorCategory.mugerCenter C).map i.F) (W : D) :
    (s.F ⋙ i.F).essImage W ↔ ∀ V, Centralizes (i.F.obj V) W := by
  rw [← map_mugerCenter, ← h]
  exact FusionImage.centralizer_essImage i.F W

end

theorem isMinimalExtension_iff {B : SuperWitt.Model ℂ} {M : Witt.Model ℂ}
    (i : LinearBraidedEmbedding ℂ B.C M.C) :
    CatLib.TensorCategory.IsMinimalExtension i.F ↔ SuperWitt.IsMinimalExtension B M i :=
  minimal_iff B.base i M.nd

end CatLib.QuantumTopology
