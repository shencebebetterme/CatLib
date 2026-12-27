/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:07:54 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardNerve
public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange

@[expose] public section

/-! # Pulling reassociations onto positive pairings -/

noncomputable section

namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory CategoricalGroup
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
open Pentagon
variable {I : Type*} [Category* I]

/-- Keep the underlying invertible bimodules and the same pairings. -/
def forgetFrame (x : DiagramFrame (products k C) I) :
    DiagramFrame (BrauerPicard.products k C) I where
  obj f := (x.obj f).positiveBimodule
  comp p := (x.comp p).val

variable {x : DiagramFrame (products k C) I} {y : (BrauerPicard.pentagon k C).Diagram I}

/-- Pull a full diagram through a comparison with positive pairings.
The tetrahedral cells and pentagon coincide with the underlying ones. -/
def pullDiagram (z : BrauerPicard.Comparison (forgetFrame x) y) :
    (pentagon k C).Diagram I where
  toDiagramFrame := x
  assoc p q r s := z.pull.assoc p q r s
  coherent := z.pull.coherent

theorem forget_pullDiagram (z : BrauerPicard.Comparison (forgetFrame x) y) :
    forgetDiagram (pullDiagram z) = z.pull := rfl

end CatLib.PicardModule
