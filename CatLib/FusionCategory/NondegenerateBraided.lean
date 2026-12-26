/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 04:14:32 +08:00
-/
module

public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.Braided.Fusion

/-! # Nondegenerate braided fusion categories

Keep the object and morphism universes independent of the ground field.
Witt generators and targets of minimal extensions use the same data.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
universe u v w
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A braided fusion category whose Müger center has no nontrivial simples. -/
structure NondegenerateBraidedFusion (k : Type w) [Field k] where
  C : Type u
  [cat : Category.{v} C]
  [fusion : BraidedFusionCategory k C]
  nd : IsMugerNondegenerate C

attribute [instance] NondegenerateBraidedFusion.cat NondegenerateBraidedFusion.fusion

end CatLib
