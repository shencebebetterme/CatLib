/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:13:30 +08:00
-/
module

public import CatLib.FusionRing.Table.MultiplicityBounds

/-! # Uniform entry bounds for a fusion table -/

@[expose] public section
namespace CatLib.FusionTable

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {dual : Fin n → Fin n}

/-- Every structure constant is bounded by the multiplicity of the table. -/
theorem coefficient_le_multiplicity (t : FusionTable n) (i j k : Fin n) :
    t i j k ≤ t.multiplicity :=
  (Finset.le_sup (f := t i j) (Finset.mem_univ k)).trans
    ((Finset.le_sup (f := fun j => Finset.univ.sup (t i j)) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => Finset.univ.sup (t i j))
        (Finset.mem_univ i)))

/-- A dimension bound gives a common finite interval for every entry. -/
theorem Laws.coefficient_le_of_globalFPDim_lt (h : t.Laws u dual) (b : ℕ)
    (cutoff : t.globalFPDim < ((b : ℝ)+1)^2) (i j k : Fin n) : t i j k ≤ b :=
  (t.coefficient_le_multiplicity i j k).trans (h.multiplicity_le_of_globalFPDim_lt b cutoff)

end CatLib.FusionTable
