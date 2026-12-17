/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:38:47 +08:00
-/
module

public import CatLib.TensorCategory.SocleTensor
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # The Loewy-length test for the Chevalley property

EGNO 4.12.7 only needs the inequality on pairs of simples. The first
socle layer is semisimple, so the bound forces the whole tensor product
of any two simples to be semisimple.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
include k

/-- The first socle layer is the whole object exactly for finite direct sums of simples. -/
theorem loewyLength_le_one_iff [LocallyFinite k C] (X : C) :
    loewyLength k X ≤ 1 ↔ IsFiniteSemisimple X := by
  rw [← show (0 : ℕ) + 1 = 1 from rfl, ← mem_coradicalFiltration_iff_loewyLength_le]
  refine ⟨fun h => ?_, IsFiniteSemisimple.mem_coradical_zero⟩
  obtain ⟨S, hs, ss⟩ := exists_semisimple_socle k X
  have layer : IsSocleLayer X 1 S := by
    simpa only [Subobject.mk_arrow] using
      ss.isSocleLayer_one S.arrow (fun T hT => by rw [Subobject.mk_arrow]; exact hs.1 hT)
  have : IsIso S.arrow :=
    (Subobject.isIso_arrow_iff_eq_top S).mpr (layer.eq_top_of_mem_coradical_zero h)
  exact ss.of_iso (asIso S.arrow).symm

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]

/-- EGNO 4.12.7. Testing (4.16) on simple pairs suffices. -/
theorem hasChevalleyProperty_iff_loewyLength_simple_tensor_le :
    HasChevalleyProperty (C := C) ↔
      ∀ (X Y : C), Simple X → Simple Y →
        loewyLength k (X ⊗ Y) ≤ loewyLength k X + loewyLength k Y - 1 := by
  refine ⟨fun h X Y _ _ => h.loewyLength_tensor_le k X Y, fun test => ?_⟩
  apply hasChevalleyProperty_of_simple_tensor k
  intro X Y hX hY
  apply (loewyLength_le_one_iff k _).mp
  have hx := (loewyLength_le_one_iff k X).mpr (IsFiniteSemisimple.of_simple X)
  have hy := (loewyLength_le_one_iff k Y).mpr (IsFiniteSemisimple.of_simple Y)
  exact (test X Y hX hY).trans (by omega)

end CatLib
