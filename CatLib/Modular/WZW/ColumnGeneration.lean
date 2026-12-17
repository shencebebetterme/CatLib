/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:25:24 +08:00
-/
module

public import CatLib.Modular.WZW.ColumnInduction
public import CatLib.Modular.WZW.SurvivingGenerators

/-! # Tensor generation from the one-box steps of an alcove -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k) (v : h.Survivor)
local notation "G" => fun _ : Unit => h.survivingLine v

/-- When all comarks equal one, a line admitting the positive one-box
steps generates every surviving line by tensor products and retracts. -/
theorem column_generates (hc : ∀ i, t.comark i = 1)
    (r : ∀ (x y : Weight t k) (j : Fin t.rank), y.degree = x.degree + columnStep j →
      Nonempty (Retract y.integrableModule (x.integrableModule ⊗ v.val.integrableModule)))
    (a : h.Survivor) :
    ∃ w, Nonempty (Retract (h.survivingLine a) (generatorWord (G) w)) := by
  let P := fun x : Weight t k => ∃ w, Nonempty (Retract
    (h.survivingLine ⟨x,h.dimension_nonzero _⟩) (generatorWord (G) w))
  refine column_induction hc (P := P) ?_ ?_ a.val
  · exact ⟨[], ⟨Retract.ofIso h.survivingVacuumIso⟩⟩
  · rintro x y i eq ⟨w,⟨p⟩⟩
    obtain ⟨d⟩ := r x y i eq
    let q := h.survivorRetract (a := ⟨x,h.dimension_nonzero _⟩)
      (b := v) (c := ⟨y,h.dimension_nonzero _⟩) d
    refine ⟨w ++ [()], ?_⟩
    unfold generatorWord
    rw [List.foldl_append]
    exact ⟨q.trans (p.map (tensorRight ((G) ())))⟩

end CatLib.WZW.DynkinType.LongestAction
