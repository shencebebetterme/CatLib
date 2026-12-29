/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:51:26 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Symbols
public import CatLib.FusionCategory.GoodReduction.PentagonUnits
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reading a recoupling from its forward symbols

The forward coefficients at any of the three unit positions are forced.
Right unitality complements the initial and middle entries already used
in the pentagon normalization for good reduction.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory MonoidalCategory CatLib.FusionChannels
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
local notation "L" => GradedVec.line k

/-- Right-unit coherence in the multiplicity-slot basis. -/
theorem last_unit (A : N.Recoupling k) (a b c : I) (i : M)
    (hi : N.allows a b c i) (q : Path I M) :
    A.F a b N.unit c (c,i,N.unitSlot) q = if q = (b,N.unitSlot,i) then 1 else 0 := by
  have e (X Y : A.Space) :
      (α_ X Y (𝟙_ A.Space)).hom = (ρ_ (X ⊗ Y)).hom ≫ X ◁ (ρ_ Y).inv := by monoidal
  have ee : Rules.assocHom A (L a) (L b) (N.tensorUnit k) =
      N.rightUnitorHom (N.tensor (L a) (L b)) ≫ N.tensorHom (𝟙 (L a)) (N.rightUnitor (L b)).inv :=
    e (L a) (L b)
  have hvec : component (Rules.assocHom A (L a) (L b) (L N.unit)) c
      (N.leftPath a b N.unit c (c,i,N.unitSlot)) =
      N.rightPath a b N.unit c (b,N.unitSlot,i) := by
    rw [ee,component_comp]
    change component _ c (component _ c
      (N.pure _ _ c N.unit c N.unitSlot
        (N.pure _ _ a b c i (lineOne a) (lineOne b)) N.unitGenerator)) = _
    rw [N.rightUnitorHom_pure,N.unitCoeff_generator,one_smul,N.tensorHom_pure,
      component_id,N.rightUnitor_inv_apply]
    rfl
  rw [← A.read_assoc,hvec,N.readRight_path]
  simp [Rules.rightValid,N.unit_right,hi,eq_comm]

end CatLib.FusionMultiplicity.Rules.Recoupling
