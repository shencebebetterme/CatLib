/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:11:05 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.TensorFormula
public import CatLib.Models.FiniteVectorSpaces
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The exterior Ext formula for finite-dimensional algebras

FGS Example 2.4, equation (11). Algebras are monoid objects in
finite-dimensional vector spaces and modules are left actions there.
Both coefficient modules can be arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
open scoped CatLib.FiniteVectorSpaces TensorProduct
open Bar Abelian
attribute [local instance] Abelian.hasFiniteBiproducts
universe u w
variable (k : Type u) [Field k]

theorem sum_units (V : FGModuleCat.{u} k) : IsSumOfTensorUnits V := by
  obtain ⟨d, L, hL, ⟨e⟩⟩ := FiniteVectorSpaces.semisimple k V
  let := hL
  exact ⟨d, ⟨e ≪≫ biproduct.mapIso
    (fun i => ((FiniteVectorSpaces.line_iso_simple k (L i)).some).symm)⟩⟩

variable (A B : FGModuleCat.{u} k) [MonObj A] [MonObj B]
  (L K : LeftActionModules (FGModuleCat.{u} k) A)
  (W W' : LeftActionModules (FGModuleCat.{u} k) B)
  (i : ℕ) [HasExt.{w} (LeftActionModules (FGModuleCat.{u} k) A)]

/-- FGS (11), over any field. -/
def algebraExt :
    relativeExt (adjunction A B) ((product A B).obj (L,W)) k ((product A B).obj (K,W')) i ≃ₗ[k]
      Ext.{w} L K i ⊗[k] (W ⟶ W') :=
  tensorFormula A B k L K i (internalHom_exists B k W W').choose_spec.some
    (FiniteVectorSpaces.semisimple k) (FiniteVectorSpaces.unit_scalars k).surjective (sum_units k _)

end LeftActionModules.Braided

end CatLib
