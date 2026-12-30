/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:06 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointPropagation
public import CatLib.FusionCategory.Unitarity.Forms.MultiplicityFree
public import CatLib.FusionCategory.Unitarity.Forms.Presentation

/-! # Tensor closure of the positive adjoint A₂ forms

The generator occurs with no multiplicities in the right fusion graph.
After resolving its tensor products, the summands of its square and
cube already give tensor closure for all five simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory Category MonoidalCategory FusionCenter ContravariantTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} {D : ContravariantTensor C}
    (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
include h

/-- Once the phase has positive real part, a conjugate-linear
contravariant tensor functor fixing the simple classes admits
a simultaneous positive calibration. -/
theorem calibrated (pos : 0 < (twistScalar ℂ r (e 3)).re) (s₀ : D.SimpleForms) :
    Nonempty D.Calibration := by
  obtain ⟨s,unit,edge⟩ := isometric_edges h r pos s₀
  have gen : D.Preserves s (s (e 3)) := by
    apply preserves_of_simples
    intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    apply admissible_of_multiplicity_free e
    · intro j
      exact (multiplicity h i j).le.trans
        ((by decide : ∀ a b, rule a 3 b ≤ 1) i j)
    intro j m
    exact edge i j ((multiplicity h i j).symm.trans m)
  have step (i j : Fin 5) (m : rule i 3 j = 1) (u : D.Preserves s (s (e i))) :
      D.Preserves s (s (e j)) :=
    Isometric.preserves (edge i j m) (u.tensor gen)
  have two : D.Preserves s (s (e 2)) := step 3 2 (by decide) gen
  have four : D.Preserves s (s (e 4)) := step 3 4 (by decide) gen
  have zero : D.Preserves s (s (e 0)) := step 4 0 (by decide) four
  have one : D.Preserves s (s (e 1)) := step 4 1 (by decide) four
  refine ⟨⟨s,unit,?_⟩⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  fin_cases i <;> assumption

end CatLib.AdjointThreeFour
