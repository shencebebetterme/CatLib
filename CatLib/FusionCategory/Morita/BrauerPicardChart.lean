/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:45:47 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardPentagon
public import CatLib.CategoryTheory.Monoidal.TensorChainComparison

@[expose] public section

/-! # Tensor charts on a Brauer–Picard simplex -/

noncomputable section
namespace CatLib.BrauerPicard.PreSimplex
open CategoryTheory
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {ι : Type} [Preorder ι] {H : Type*} [Category* H]

/-- An inclusion of all the edge categories into one tensor category. -/
abbrev Chart (x : PreSimplex k C ι) (D : TensorReassociation H) :=
  x.chain.Comparison (TensorChain.constant ι D)

end CatLib.BrauerPicard.PreSimplex
