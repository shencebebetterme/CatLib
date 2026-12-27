/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:13:51 +08:00
-/
module

public import CatLib.Models.SlTwo.CombVolume
public import CatLib.Models.SlTwo.HandleMultiplicity
public import CatLib.NumberTheory.CyclicExpansion.MassBound

/-! # Lattice rank hypotheses for SU(2) paired paths
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Comb
open CyclicExpansion Filter Module

variable {g j : ℕ}

/-- For a fixed margin, the comb point sets satisfy the volume and
dimension conditions of the lattice rank theorem at all large levels. -/
theorem eventually_lattice_level (hg : 2 ≤ g) (hj : Even j) (w : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∀ M : ℕ, ∀ᶠ r : ℕ in atTop,
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (e : (CombIndex g → ℤ) → Fin (j+1) → W),
        finrank ℂ W ≤ handleMultiplicity (r-2) g j →
        LinearIndependent ℂ (fun x : combPoints g j r w × Fin (j+1) => e x.1 x.2) →
        IsLatticeLevel e (combPoints g j r w) r 1 M
          (handleMultiplicity (r-2) g 0) (j+1) c ε := by
  obtain ⟨c,hc,he⟩ := exists_combPoints_bounds hg hj w
  refine ⟨c,hc,fun ε hε M => ?_⟩
  obtain ⟨r₀,hr₀⟩ := he ε hε M
  filter_upwards [eventually_ge_atTop r₀,eventually_ge_atTop 2] with r hr hr'
  obtain ⟨k,rfl⟩ : ∃ k, r = k + 2 := ⟨r-2,by omega⟩
  intro W _ _ _ e hdim hli
  obtain ⟨hv,hu,hb,hi⟩ := hr₀ _ hr
  refine ⟨?_,?_,?_,hli,hi⟩
  · rw [card_combIndex hg]
    exact hv
  · rw [card_combIndex hg]
    exact (Nat.cast_le.mpr hdim).trans hu
  intro σ hσ i
  simpa using hb σ hσ i

end CatLib.SlTwo.Comb
