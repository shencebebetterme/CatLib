/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:03:47 +08:00
-/
module

public import CatLib.Models.RepD14.Pentagon
public import CatLib.FusionCategory.Matrix.NormalForm

/-! # Matrix fusion categories of dihedral type

The unit channels on the doublets have coefficient 1/2 in both
directions, uniformly in the seventh root. This gives both snake
identities using the same normalization in every model.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14
open CategoryTheory MonoidalCategory FSymbol Symbols
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Trivalent bases in the fixed dihedral gauge. -/
abbrev Presentation (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  NormalForm ℂ N 0 (fun z : Root => symbol z) C

theorem weighted : Dihedral.Symbols.Weighted numerator invNumerator := by decide +kernel

theorem vacuum_numerator :
    ∀ i, numerator i i i i 0 0 = ⟨if i.val < 2 then 2 else 1,0⟩ := by decide +kernel

/-- Finite sums of five simples with the marked associator specified by z. -/
def TensorModel (_z : Root) := FusionMat.Obj ℂ Label

namespace TensorModel
variable (z : Root)

instance category : Category.{0} (TensorModel z) := FusionMat.category

section
local instance : MonoidalCategory (TensorModel z) :=
  FusionMat.monoidalCategory _ _ _ _ (coherent z.property)

theorem rigid : Nonempty (RigidCategory (TensorModel z)) :=
  weighted.rigid (coherent z.property) vacuum_numerator

instance fusion : FusionCategory ℂ (TensorModel z) :=
  (coherent z.property).fusion (rigid z)

end

/-- The canonical labelled bases of the matrix realization. -/
def presentation : Presentation (TensorModel z) :=
  FusionMat.Coherent.normalForm (fun w : Root => symbol w) z (coherent z.property) (rigid z)

end TensorModel
end CatLib.RepD14
