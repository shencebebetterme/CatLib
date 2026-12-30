/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:09:34 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses
public import CatLib.FusionCategory.Dimension.Intrinsic

/-! # Complex conjugation preserves the intrinsic dimension of any fusion category -/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Total positivity makes the intrinsic dimension real. No choice of a
pivotal structure is needed. -/
theorem FusionCategory.star_globalDim (C : Type*) [Category* C] [FusionCategory ℂ C] :
    starRingAut (TensorCategory.globalDim ℂ C) = TensorCategory.globalDim ℂ C := by
  obtain ⟨t,_,e⟩ := (intrinsicDim_totallyPositive ℂ C).choose_spec (algebraicClosure ℚ ℂ).val
  change TensorCategory.globalDim ℂ C = (t : ℂ) at e
  rw [e]
  exact Complex.conj_ofReal t

namespace FusionTable.Realization
variable {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
    (P : Realization ℂ h)

theorem globalDim_star :
    TensorCategory.globalDim ℂ (P.conjugate starRingAut).C = TensorCategory.globalDim ℂ P.C :=
  (conjugate_globalDim (C := P.C) starRingAut).trans (FusionCategory.star_globalDim P.C)

theorem pseudoUnitary_star_iff :
    IsPseudoUnitary (P.conjugate starRingAut).C ↔ IsPseudoUnitary P.C := by
  rw [pseudoUnitary_iff,pseudoUnitary_iff,globalDim_star]

end FusionTable.Realization
end CatLib
