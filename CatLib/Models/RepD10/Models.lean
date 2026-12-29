/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:22 +08:00
-/
module

public import CatLib.Models.RepD10.Pentagon
public import CatLib.FusionCategory.FSymbol.NormalForm
public import CatLib.FusionCategory.Matrix.Fusion

/-! # Matrix fusion categories of dihedral type

The unit channels on the doublets have coefficient 1/2 in both
directions, uniformly in the fifth root. This gives both snake
identities using the same normalization in every model.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10
open CategoryTheory MonoidalCategory FSymbol Symbols
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Trivalent bases in the fixed dihedral gauge. -/
abbrev Presentation (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  NormalForm ℂ N 0 (fun z : Root => symbol z) C

/-- Finite sums of four simples with the marked associator specified by z. -/
def TensorModel (_z : Root) := FusionMat.Obj ℂ (Fin 4)

namespace TensorModel
variable (z : Root)

instance category : Category.{0} (TensorModel z) := FusionMat.category

section
local instance : MonoidalCategory (TensorModel z) :=
  FusionMat.monoidalCategory _ _ _ _ (coherent z.property)

theorem rigid : Nonempty (RigidCategory (TensorModel z)) := by
  exact Dihedral.Symbols.rigid (A := numerator) (B := invNumerator)
    (coherent z.property) (by decide) (by decide +kernel) (by decide +kernel)

instance fusion : FusionCategory ℂ (TensorModel z) :=
  (coherent z.property).fusion (rigid z)

end

/-- The canonical labelled bases of the matrix realization. -/
def presentation : Presentation (TensorModel z) :=
  ⟨FusionMat.realization (coherent z.property),Iso.refl _,
    FusionMat.realization_isUnital (coherent z.property),
    FusionMat.realization_generates (coherent z.property),z,
    FusionMat.realization_fSymbol (coherent z.property)⟩

end TensorModel
end CatLib.RepD10
