/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:28:43 +08:00
-/
module

public import CatLib.Models.SlTwo.BosonAlgebra
public import CatLib.Modular.UnmarkedData

/-! # Shifting the vacuum in SU(2) at levels divisible by four

The top weight is a nontrivial simple current of trivial twist.
Its monodromy changes ribbon signs while leaving the unmarked
matrices unchanged. The first example has rank five.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory FusionCenter Boson
set_option backward.isDefEq.respectTransparency false

/-- The standard ribbon and its translation by the top weight are
inequivalent for every positive level divisible by four. -/
theorem vacuum_shift {N : ℕ} (h : 0 < N) :
    let r := RibbonCategory.ribbon (C := SU2 (4*N))
    let s := r.translate (J N) (square N)
    s.IsModular ℂ ∧ ¬ PositiveRibbon s ∧
      TensorCategory.HaveSameModularData ℂ r.θ s.θ ∧
      ¬ TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ := by
  apply RibbonStructure.translate_obstruction (modular _).modular (standard_positive _)
  · rw [J,twistScalar_label,twist_boson]
  · rw [J,← label_zero]
    exact (labels _).injective.ne (boson_ne_zero h)

/-- The rank-five case on the usual four-level category. -/
theorem rankFive_vacuum_shift :
    ∃ r s : RibbonStructure (SU2 4), Nat.card (SimpleClass (SU2 4)) = 5 ∧
      r.IsModular ℂ ∧ s.IsModular ℂ ∧ PositiveRibbon r ∧ ¬ PositiveRibbon s ∧
      TensorCategory.HaveSameModularData ℂ r.θ s.θ ∧
      ¬ TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ := by
  obtain ⟨m,p,a,b⟩ := vacuum_shift (N := 1) (by decide)
  exact ⟨_,_,rank 4,(modular 4).modular,m,standard_positive 4,p,a,b⟩

end CatLib.SlTwo.SU2
