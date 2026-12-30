/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:54:26 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Pentagon
public import CatLib.Models.RankFour.InvolutionBases
public import CatLib.FusionCategory.Matrix.Fusion

/-! # Realizing each S′ phase by a complex fusion category

The generating simple objects at indices 2 and 3 form a dual pair. Their
two zigzag coefficients differ. The inverse matrices supply precisely
the matching coefficients for the opposite zigzags.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open CategoryTheory MonoidalCategory FSymbol Symbols
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- Finite direct sums of the four labels with the S′ associator at `z`. -/
def TensorModel (_z : Phase) := FusionMat.Obj ℂ Label

namespace TensorModel
variable (z : Phase)

instance category : Category.{0} (TensorModel z) := FusionMat.category

def zigzag (a : Label) : ℂ :=
  ![1,-1,1 - z.val^2 - z.val^3,1 + z.val + z.val^2] a

theorem vacuum (a : Label) : zigzag z a *
    symbol z a (Model.evenPartSPrime.dual a) a a 0 0 = 1 := by
  have e : ∀ i : Label, entry false i (Model.evenPartSPrime.dual i) i i 0 0 =
      ![⟨2,0,0,0⟩,⟨-2,0,0,0⟩,⟨2,-2,2,0⟩,⟨2,0,-2,2⟩] i := by decide
  rw [symbol, e]
  fin_cases a <;> norm_num [zigzag, Cycl.eval]
  · linear_combination -z.val * z.property
  · linear_combination z.val * z.property

theorem admissible : Admissible (symbol z) := by
  refine ⟨supported z,pentagon z.property,normalized z,⟨_,isInverse z.property⟩,?_⟩
  exact right_ne_zero_of_mul (show zigzag z 2 * symbol z 2 3 2 2 0 0 ≠ 0 from
    (vacuum z 2).trans_ne one_ne_zero)

theorem inverse_vacuum (i : Label) :
    zigzag z i * inverse z (Model.evenPartSPrime.dual i) i (Model.evenPartSPrime.dual i)
      (Model.evenPartSPrime.dual i) 0 0 = 1 := by
  let d := Model.evenPartSPrime.dual
  have e : ∀ i, entry true (d i) i (d i) (d i) 0 0 = entry false i (d i) i i 0 0 :=
    by decide
  rw [inverse,e]
  exact vacuum z i

section
local instance : MonoidalCategory (TensorModel z) :=
  FusionMat.monoidalCategory _ _ _ _ (coherent z.property)

theorem rigid : Nonempty (RigidCategory (TensorModel z)) := by
  let d := Model.evenPartSPrime.dual
  exact (coherent z.property).rigid d (by intro i; fin_cases i <;> rfl)
    (by decide) (zigzag z) (vacuum z) (inverse_vacuum z)

instance fusion : FusionCategory ℂ (TensorModel z) :=
  (coherent z.property).fusion (rigid z)

end

/-- The chosen trivalent bases of the four simple objects. -/
def basis : Realization ℂ (TensorModel z) allows := FusionMat.realization (coherent z.property)

theorem generates : (basis z).Generates := FusionMat.realization_generates (coherent z.property)
theorem unital : (basis z).IsUnital 0 (Iso.refl _) :=
  FusionMat.realization_isUnital (coherent z.property)
theorem associator : (basis z).fSymbol = symbol z :=
  FusionMat.realization_fSymbol (coherent z.property)

def labels : Label ≃ SimpleClass (TensorModel z) := (basis z).classes (generates z)

theorem table : categoryTable ℂ (labels z) = Model.evenPartSPrime.table := by
  funext i j k
  rw [categoryTable, labels, (basis z).classes_multiplicity (generates z)]
  exact (FreeInvolution.table_entry true i j k).symm

end TensorModel

end CatLib.RankFour.SPrime
