/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:12:14 +08:00
-/
module

public import CatLib.Modular.WZW.DiagonalTranslation
public import CatLib.Modular.WZW.TypeE8Diagonal

/-! # Lifting two independent diagonal copies for E₈

On a one-node label a nonzero diagonal map has only one nonzero
raising coordinate on its highest coefficient. Translation preserves
this coefficient, so maps coming from distinct nodes stay independent.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory MonoidalCategory Module DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk

private theorem supported_diagonal (b : Weight .E₈ k) (i : Fin 8)
    (hb : ∀ u, u ≠ i → b.val u = 0)
    (f : b.integrableModule ⟶ b.integrableModule ⊗ (V).integrableModule) (hf : f ≠ 0) :
    zeroCoord hk i (b.diagonalCoeff (V) f) ≠ 0 ∧
    ∀ j, j ≠ i → zeroCoord hk j (b.diagonalCoeff (V) f) = 0 := by
  have hs (j : Fin 8) (h : j ≠ i) : zeroCoord hk j (b.diagonalCoeff (V) f) = 0 :=
    zeroCoord_of_killed hk j _ (b.diagonalCoeff_killed (V) f j (hb j h))
  refine ⟨fun e => b.diagonalCoeff_ne (V) f hf
    (zeroCoord_injective hk _ (b.diagonalCoeff_proj (V) f) ?_),hs⟩
  intro j
  by_cases h : j = i
  · exact h.symm ▸ e
  exact hs j h

theorem diagonal_lower (a b c : Weight .E₈ k) (hle : b.val ≤ a.val) (hle' : c.val ≤ a.val)
    (i j : Fin 8) (ne : i ≠ j)
    (hb : ∀ u, u ≠ i → b.val u = 0) (hc : ∀ u, u ≠ j → c.val u = 0)
    (f : b.integrableModule ⟶ b.integrableModule ⊗ (V).integrableModule)
    (g : c.integrableModule ⟶ c.integrableModule ⊗ (V).integrableModule)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    2 ≤ finrank ℂ (a.integrableModule ⟶ a.integrableModule ⊗ (V).integrableModule) := by
  obtain ⟨u,hu⟩ := a.diagonal_translate b (V) hle f
  obtain ⟨v,hv⟩ := a.diagonal_translate c (V) hle' g
  obtain ⟨h₁,h₂⟩ := supported_diagonal hk b i hb f hf
  obtain ⟨h₃,h₄⟩ := supported_diagonal hk c j hc g hg
  let L := ((zeroCoord hk i).prod (zeroCoord hk j)).comp (a.diagonalCoeff (V))
  have he : Function.Surjective L := by
    rintro ⟨x,y⟩
    refine ⟨(x / zeroCoord hk i (b.diagonalCoeff (V) f)) • u +
      (y / zeroCoord hk j (c.diagonalCoeff (V) g)) • v,?_⟩
    rw [map_add,map_smul,map_smul]
    ext <;> simp [L,hu,hv,h₂ j ne.symm,h₄ i ne,div_mul_cancel₀ _ h₁,div_mul_cancel₀ _ h₃]
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_surjective he

end CatLib.WZW.TypeE8
