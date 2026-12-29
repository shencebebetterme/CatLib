/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:55:16 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.LineDuality

/-! # The self-pairing loop on an admissible vacuum channel

The common vacuum coefficient of F and G is the reciprocal loop value.
This calculation does not use a pivotal structure or a positive dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory CatLib.FusionChannels
set_option backward.isDefEq.respectTransparency false

universe z
variable {I : Type z} {M : Type} {k : Type z}
    [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Field k]

theorem pairCup_comp_pairCap (N : Rules I M) (a b : I) (s : k)
    (h : N.allows a b N.unit N.unitSlot) :
    N.pairCup a b s ≫ N.pairCap a b = s • 𝟙 (N.tensorUnit k) := by
  apply from_line_ext
  change component _ N.unit N.unitGenerator = component _ N.unit N.unitGenerator
  rw [component_comp,pairCup_generator,map_smul,pairCap_generator _ _ _ h,
    component_smul_apply,component_id]

theorem Recoupling.vacuum_loop {N : Rules I M} (A : N.Recoupling k) (a : I)
    (uniqueVac : ∀ i, N.allows a a N.unit i = decide (i = N.unitSlot))
    (nonzero : A.F a a a a N.vacuum N.vacuum ≠ 0)
    (inverse : A.G a a a a N.vacuum N.vacuum = A.F a a a a N.vacuum N.vacuum) :
    let p := A.exactPairingOfVacuum a a uniqueVac nonzero inverse
    p.coevaluation' ≫ p.evaluation' =
      (A.F a a a a N.vacuum N.vacuum)⁻¹ • 𝟙 (𝟙_ A.Space) := by
  exact N.pairCup_comp_pairCap a a _ (by simp [uniqueVac])

end CatLib.FusionMultiplicity.Rules
