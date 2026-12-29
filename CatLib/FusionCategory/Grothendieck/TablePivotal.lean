/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:47:35 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # Pivotal characters on numbered simple classes -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C)

theorem pivotalDimension_unit_class : pivotalDimension k p (fusionUnitClass (C := C) k).rep = 1 :=
  (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso k))).trans
    (pivotalDimension_unit_over k p)

/-- The character identity holds for any numbering, over the coefficient
field itself, including non-spherical pivots. -/
theorem categoryTable_pivotal {n : ℕ} (e : Fin n ≃ SimpleClass C) (i j : Fin n) :
    pivotalDimension k p (e i).rep * pivotalDimension k p (e j).rep =
      ∑ l, (categoryTable k e i j l : k) * pivotalDimension k p (e l).rep := by
  let := Fintype.ofEquiv (Fin n) e
  rw [← pivotalDimension_tensor, pivotalDimension_sum_simples, ← e.sum_comp]
  rfl

end CatLib
