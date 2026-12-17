/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:09:22 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Fermion
public import CatLib.FusionCategory.Witt.Positive

/-! # Ising data needed to condense a pair of fermions -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter

/-- A four-dimensional positive modular category with a fermion and a fixed spin object.
Only the positive twist on the spin is prescribed. -/
structure IsingFactor (X : Witt.Model ℂ) (t : ℂ) where
  r : RibbonStructure X.C
  positive : PositiveRibbon r
  dim : fusionGlobalFPDim (C := X.C) ℂ = 4
  f : X.C
  s : X.C
  fermion : IsFermion f
  simple : Simple s
  fixed : Nonempty (s ⊗ f ≅ s)
  spin : r.θ.hom.app s = t • 𝟙 s

end CatLib.ModularHeight
