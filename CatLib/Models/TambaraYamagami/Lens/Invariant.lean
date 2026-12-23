/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:30:48 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Theorems
public import CatLib.FusionCategory.LensSpace.Invariant

/-! # Evaluating the Tambara–Yamagami invariant without a marking -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter LensSpace.Geometry
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

def onLens (h : LensSpace.IsLens Y) : ℂ := stateSum χ τ h.framing

theorem onLens_map (h : LensSpace.IsLens Y) (e : Y ≃ₜ Z) :
    onLens χ τ (h.map e) = onLens χ τ h := by
  rw [onLens,onLens,h.framing_map e]

theorem onLens_eq (h : LensSpace.IsLens Y) {n : ℕ} (e : Space n ≃ₜ Y) :
    onLens χ τ h = stateSum χ τ n := by rw [onLens,h.framing_of e]

theorem onLens_odd (h : LensSpace.IsLens Y) (y : Y) (ho : Odd (sSup (degrees y))) :
    onLens χ τ h = torsion A (sSup (degrees y)) / (2 * (Fintype.card A : ℂ)) := by
  rw [h.at_point y] at ho ⊢
  exact stateSum_odd χ τ ho

theorem onLens_even (h : LensSpace.IsLens Y) (y : Y) (j : ℕ)
    (he : sSup (degrees y) = 2*j) :
    onLens χ τ h = (torsion A (2*j) + spectrum χ τ j) / (2 * (Fintype.card A : ℂ)) := by
  rw [onLens,← h.at_point y,he,stateSum_even]

variable {χ τ} {ψ : B → B → ℂˣ} {σ : ℂ} [IsParameterPair ψ σ]

/-- The unmarked topological hypothesis suffices for all the reconstruction
conclusions. Small spaces already include every standard model. -/
theorem onLens_iff :
    (∀ (X : Type) [TopologicalSpace X] (h : LensSpace.IsLens X),
      onLens χ τ h = onLens ψ σ h) ↔ (∀ n, stateSum χ τ n = stateSum ψ σ n) := by
  constructor
  · intro H n
    let e := Homeomorph.refl (Space n)
    have h : LensSpace.IsLens (Space n) := ⟨n,⟨e⟩⟩
    exact (onLens_eq χ τ h e).symm.trans ((H _ h).trans (onLens_eq ψ σ h e))
  exact fun H _ _ h => H h.framing

end CatLib.TambaraYamagami.Lens
