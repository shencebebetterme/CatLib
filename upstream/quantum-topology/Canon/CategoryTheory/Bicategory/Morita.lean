/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.FullyDualizable
public import Canon.CategoryTheory.Bicategory.Monoidal.Defs
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory MonObj ComonObj

namespace CategoryTheory

attribute [local instance] Bimod.monBicategory

section Plumbing

variable (K : Type u) [CommRing K]

instance _root_.ModuleCat.preservesColimitsOfSize_tensorRight (X : ModuleCat.{u} K) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end Plumbing

end CategoryTheory
