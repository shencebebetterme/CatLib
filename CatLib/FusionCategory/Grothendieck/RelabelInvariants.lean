/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:35:01 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Recovering integrality from a fusion rule

An identification of the unnumbered fusion rule with a finite table
supplies its own numbering. This transports the spectral dimensions
to the simple objects, hence tests integrality on the table alone.
-/

@[expose] public section
namespace CatLib.FusionTable.Relabels
open CategoryTheory

variable {k : Type*} [Field k] {C : Type*} [Category* C] {n : ℕ} {t : FusionTable n}

variable [IsAlgClosed k] [FusionCategory k C]

theorem category_globalFPDim (h : Relabels (categoryRule k C) t) :
    fusionGlobalFPDim (C := C) k = t.globalFPDim := by
  obtain ⟨e,rfl⟩ := h.exists_categoryTable
  exact (categoryTable_globalFPDim k e).symm

theorem integral_iff (h : Relabels (categoryRule k C) t) :
    IsIntegralFusion (C := C) k ↔ ∀ i, ∃ z : ℤ, t.fpDim i = z := by
  obtain ⟨e,rfl⟩ := h.exists_categoryTable
  simp only [categoryTable_fpDim]
  refine ⟨fun int i => int _,fun hi X => ?_⟩
  let := Fintype.ofEquiv (Fin n) e
  choose z hz using hi
  refine ⟨∑ i, (Module.finrank k ((e i).rep ⟶ X) : ℤ) * z i,?_⟩
  rw [fusionFPDim_sum_simples,← e.sum_comp]
  simp [hz]

end CatLib.FusionTable.Relabels
