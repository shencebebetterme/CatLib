/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:30:32 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.IsingBranches
public import CatLib.FusionCategory.ModularHeight.IsingGalois

/-! # The two Galois rows of the symplectic Ising extension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory ModularHeight
open Ising (phase_mod ζ_pow_eight)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (σ : ℂ ≃+* ℂ)

private theorem neg_root {j : ℕ} (h : σ Ising.ζ = Ising.ζ ^ j) (k : j = 3 ∨ j = 11) :
    σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) := by
  rw [← Ising.dimension_spin,Ising.spin_root,map_sub,map_pow,map_pow,h,← pow_mul,← pow_mul,
    ← phase_mod (j * 2),← phase_mod (j * 6)]
  rcases k with rfl|rfl <;> change Ising.ζ ^ 6 - Ising.ζ ^ 2 = -(Ising.ζ ^ 2 - Ising.ζ ^ 6) <;> ring

/-- For the third-power automorphism the inherited spin twist is Ising.ζ¹⁵.
The positive local ribbon has spin twist Ising.ζ⁷. -/
theorem exists_ising_extension_3 (h : σ Ising.ζ = Ising.ζ ^ 3) :
    Nonempty (IsingExtension (E.conjugate σ) (Ising.ζ ^ 15) (Ising.ζ ^ 7)) := by
  obtain ⟨P,sq⟩ := exists_ising_extension
  have Q := P.conjugate sq σ (neg_root σ h (.inl rfl))
  have e : σ (Ising.ζ ^ 5) = Ising.ζ ^ 15 := by rw [map_pow,h,← pow_mul]
  have a : -(Ising.ζ ^ 15) = Ising.ζ ^ 7 := by
    rw [show 15 = 8+7 from rfl,pow_add,ζ_pow_eight,neg_one_mul,neg_neg]
  rw [e,a] at Q
  exact Q

/-- For the eleventh-power automorphism the inherited spin twist is Ising.ζ⁷.
The positive local ribbon has spin twist Ising.ζ¹⁵. -/
theorem exists_ising_extension_11 (h : σ Ising.ζ = Ising.ζ ^ 11) :
    Nonempty (IsingExtension (E.conjugate σ) (Ising.ζ ^ 7) (Ising.ζ ^ 15)) := by
  obtain ⟨P,sq⟩ := exists_ising_extension
  have Q := P.conjugate sq σ (neg_root σ h (.inr rfl))
  have e : σ (Ising.ζ ^ 5) = Ising.ζ ^ 7 := by rw [map_pow,h,← pow_mul,← phase_mod (11*5)]
  have a : -(Ising.ζ ^ 7) = Ising.ζ ^ 15 := by
    rw [show 15 = 8+7 from rfl,pow_add,ζ_pow_eight,neg_one_mul]
  rw [e,a] at Q
  exact Q

end CatLib.WZW.SymplecticFour
