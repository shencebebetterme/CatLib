/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:59:37 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedTensor
public import CatLib.TwoCategory.Modules.Relative.AssociatorPoints

/-! # Naturality of reassociation on marked families -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    {M M' : MarkedFamily k I A B} {N N' : MarkedFamily k I B C}
    {P P' : MarkedFamily k I C D}

/-- Naturality of the associator is compatible with the chosen images. -/
def Cell.assocNatural (F : Arrow M M') (G : Arrow N N') (H : Arrow P P') :
    Cell (((F.tensor G).tensor H).comp (Arrow.assoc M' N' P'))
      ((Arrow.assoc M N P).comp (F.tensor (G.tensor H))) where
  iso := relativeAssociatorNatural F.map G.map H.map
  comm i := AssociatorNaturality.comm F.map G.map H.map (F.pt i) (G.pt i) (H.pt i)

end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
