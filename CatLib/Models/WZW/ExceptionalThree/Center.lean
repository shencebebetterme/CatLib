/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:37:28 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.LevelOne
public import CatLib.FusionCategory.ModularHeight.IsingReversed
public import CatLib.FusionCategory.Witt.NegativeProduct

/-! # Both center decompositions of the Izumi–Xu condensation -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 50000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] comm localFusion localRigid
open Finset
open scoped ComplexConjugate
open ModularHeight

theorem opposite_of_charge {X Y : Witt.Model ℂ} [Fintype (SimpleClass X.C)]
    [Fintype (SimpleClass Y.C)] {r : RibbonStructure X.C} {s : RibbonStructure Y.C}
    (dx : fusionGlobalFPDim (C:=X.C) ℂ = 3) (dy : fusionGlobalFPDim (C:=Y.C) ℂ = 3)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (c : multiplicativeCentralCharge r = ξ) (d : multiplicativeCentralCharge s = conj ξ) :
    Nonempty (Witt.EquivModels X Y.reverse) :=
  Witt.equivalence_three (X:=X) (Y:=Y.reverse) dx dy hr (reverse_positive (X:=Y) hs)
    (c.trans ((reverse_charge (X:=Y) hs).trans
      ((congrArg conj d).trans (starRingEnd_self_apply ξ))).symm)

theorem opposite_levels (t u : DynkinType)
    (dx : fusionGlobalFPDim (C:=(level t).C) ℂ = 3)
    (dy : fusionGlobalFPDim (C:=(level u).C) ℂ = 3)
    (c : ∀ [Fintype (SimpleClass (level t).C)], multiplicativeCentralCharge (ribbon t) = ξ)
    (d : ∀ [Fintype (SimpleClass (level u).C)], multiplicativeCentralCharge (ribbon u) = conj ξ) :
    Nonempty (Witt.EquivModels (level t) (level u).reverse) :=
  @opposite_of_charge (level t) (level u) (SimpleClass.fintype ℂ (level t).C)
    (SimpleClass.fintype ℂ (level u).C) (ribbon t) (ribbon u)
    dx dy (quantumModel_positive t 1) (quantumModel_positive u 1)
    (@c (SimpleClass.fintype ℂ (level t).C))
    (@d (SimpleClass.fintype ℂ (level u).C))

theorem opposite : Nonempty (Witt.EquivModels sl3 levelE.reverse) :=
  opposite_levels (.A 2) .E₆ sl3_dim exceptional_dim_one (@sl3_charge) (@exceptional_charge)

/-- The paper uses the right-module product with inverse crossing. -/
@[instance_reducible] def xuFusion : FusionCategory ℂ IX :=
  RightModules.negativeFusion ℂ A₁.X etale

attribute [local instance] xuFusion

def xuCenter := @Witt.center ℂ _ _ _ IX _ xuFusion

def replaceLocal {X Y Z U : Witt.Model ℂ} (p : Witt.Product X Y.reverse Z)
    (e : Witt.EquivModels Y U) : Witt.Product X U.reverse Z :=
  p.precompose LinearBraidedEquivalence.refl e.symm.reverse

def centerE : Witt.Product ambient levelE.reverse xuCenter :=
  replaceLocal (Y:=loc) (U:=levelE) (ambient.negativeProduct A₁.X etale) local_equiv.some

def centerA : Witt.Product ambient sl3 xuCenter :=
  centerE.precompose LinearBraidedEquivalence.refl opposite.some

end CatLib.WZW.ExceptionalThree
