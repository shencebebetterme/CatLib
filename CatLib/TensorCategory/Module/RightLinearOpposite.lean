/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:29:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleFunctors

/-! # Right lineators and the reversed tensor category

Right module functors over `D` are left module functors over `Dᴹᵒᵖ`.
The following conversions keep all components, including the inverse
lineators, unchanged. They are explicit to avoid loops in instance search.
-/

@[expose] public section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {D M N : Type*} [Category* D] [Category* M] [Category* N]
    [MonoidalCategory D] [MonoidalRightAction D M] [MonoidalRightAction D N]

/-- View `F(m) · Y ≅ F(m · Y)` as the lineator over `Dᴹᵒᵖ`. -/
def ofRightLinear (D : Type*) [Category* D] [MonoidalCategory D]
    [MonoidalRightAction D M] [MonoidalRightAction D N]
    (F : M ⥤ N) [F.RightLinear D] : ModuleFunctor Dᴹᵒᵖ M N where
  toFunctor := F
  linear := {
    μₗ := fun Y m => μᵣ F m Y.unmop
    δₗ := fun Y m => δᵣ F m Y.unmop
    μₗ_naturality_left := fun f m => μᵣ_naturality_right F m f.unmop
    μₗ_naturality_right := fun Y {_ _} f => μᵣ_naturality_left F f Y.unmop
    μₗ_associativity := fun Y Z m => μᵣ_associativity F m Z.unmop Y.unmop
    μₗ_unitality := fun m => μᵣ_unitality (C := D) F m
    δₗ_naturality_left := fun f m => δᵣ_naturality_right F m f.unmop
    δₗ_naturality_right := fun Y {_ _} f => δᵣ_naturality_left F f Y.unmop
    δₗ_associativity := fun Y Z m => δᵣ_associativity F m Z.unmop Y.unmop
    δₗ_unitality_inv := fun m => δᵣ_unitality_inv (C := D) F m
    μₗ_comp_δₗ := fun Y m => μᵣ_comp_δᵣ F m Y.unmop
    δₗ_comp_μₗ := fun Y m => δᵣ_comp_μᵣ F m Y.unmop }

/-- Recover the original right lineator from the left one over `Dᴹᵒᵖ`. -/
@[instance_reducible] def toRightLinear (F : ModuleFunctor Dᴹᵒᵖ M N) :
    F.toFunctor.RightLinear D where
  μᵣ m Y := μₗ F.toFunctor (mop Y) m
  δᵣ m Y := δₗ F.toFunctor (mop Y) m
  μᵣ_naturality_left f Y := μₗ_naturality_right F.toFunctor (mop Y) f
  μᵣ_naturality_right m {_ _} f := μₗ_naturality_left F.toFunctor f.mop m
  μᵣ_associativity m Y Z := μₗ_associativity F.toFunctor (mop Z) (mop Y) m
  μᵣ_unitality m := μₗ_unitality (C := Dᴹᵒᵖ) F.toFunctor m
  δᵣ_naturality_left f Y := δₗ_naturality_right F.toFunctor (mop Y) f
  δᵣ_naturality_right m {_ _} f := δₗ_naturality_left F.toFunctor f.mop m
  δᵣ_associativity m Y Z := δₗ_associativity F.toFunctor (mop Z) (mop Y) m
  δᵣ_unitality_inv m := δₗ_unitality_inv (C := Dᴹᵒᵖ) F.toFunctor m
  μᵣ_comp_δᵣ m Y := μₗ_comp_δₗ F.toFunctor (mop Y) m
  δᵣ_comp_μᵣ m Y := δₗ_comp_μₗ F.toFunctor (mop Y) m

end CatLib.ModuleFunctor
