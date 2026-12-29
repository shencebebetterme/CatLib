/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:35 +08:00
-/
module

public import CatLib.FusionRing.Table.Spectral

/-! # Verifying positive integer dimension vectors

The products and the sum of the squares can be checked in the natural
numbers before identifying the entries with spectral radii.
-/

@[expose] public section
namespace CatLib.FusionTable.DimensionCharacter

variable {n : ℕ} {t : FusionTable n} {d : Fin n → ℕ}

theorem of_nat (h : (∀ i, 0 < d i) ∧ ∀ i j, d i * d j = ∑ k, t i j k * d k) :
    t.DimensionCharacter (fun i => (d i : ℝ)) :=
  ⟨fun i => by exact_mod_cast h.1 i, fun i j => by exact_mod_cast h.2 i j⟩

theorem integral (h : t.DimensionCharacter (fun i => (d i : ℝ))) (i : Fin n) :
    ∃ z : ℤ, t.fpDim i = z :=
  ⟨d i, by rw [h.fpDim_eq, Int.cast_natCast]⟩

theorem global_eq_nat (h : t.DimensionCharacter (fun i => (d i : ℝ))) {m : ℕ}
    (total : ∑ i, d i ^ 2 = m) : t.globalFPDim = m := by
  rw [h.globalFPDim_eq]
  exact_mod_cast total

end CatLib.FusionTable.DimensionCharacter
