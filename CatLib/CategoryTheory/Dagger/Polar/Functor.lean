/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:47:09 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Iso

/-! # Dagger functors preserve the positive and unitary polar factors -/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory
variable {C D : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  [Category* D] [Preadditive D] [Linear ℂ D] [CStarCategory D]
  {X Y : C} {F : C ⥤ D} (u : Unitary.PreservesDagger F)
  {p : X ⟶ X}

include u

theorem Positive.map (h : Positive p) : Positive (F.map p) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨F.map a, by rw [F.map_comp, u]⟩

theorem map_root (h : Positive p) : F.map (root h) = root (h.map u) := by
  apply ((root_positive h).map u).unique (root_positive _)
  rw [← F.map_comp, root_square, root_square]

theorem map_modulus (e : X ≅ Y) : F.mapIso (modulus e) = modulus (F.mapIso e) := by
  apply Iso.ext
  change F.map (modulus e).hom = _
  apply ((modulus_positive e).map u).unique (modulus_positive _)
  rw [← F.map_comp, modulus_square, F.map_comp, u, modulus_square]
  rfl

theorem map_phase (e : X ≅ Y) : F.mapIso (phase e) = phase (F.mapIso e) := by
  simp only [phase, F.mapIso_trans, F.mapIso_symm, map_modulus u]

end CatLib.CStarCategory
