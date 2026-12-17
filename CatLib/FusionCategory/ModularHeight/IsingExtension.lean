/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:15:16 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingNumbering

/-! # An Ising extension with specified ambient and local spin twists -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter

/-- The local positive ribbon can differ from the one inherited from the
ambient ribbon. The two spin twists are recorded in that order by `b` and `a`. -/
structure IsingExtension (X : Witt.Model ℂ) (a b : ℂ) where
  K : X.C
  [mon : MonObj K]
  hK : IsConnectedEtaleAlgebraObject ℂ K
  F : IsingFactor (X.condense K hK) b
  r : RibbonStructure X.C
  normK : Module.finrank ℂ (K ⟶ K) = 2
  normF : Module.finrank ℂ (F.f.obj.A ⟶ F.f.obj.A) = 2
  normS : Module.finrank ℂ (F.s.obj.A ⟶ F.s.obj.A) = 2
  twistK : r.θ.hom.app K = 𝟙 _
  twistF : r.θ.hom.app F.f.obj.A = -𝟙 _
  twistS : r.θ.hom.app F.s.obj.A = a • 𝟙 _

attribute [instance] IsingExtension.mon

end CatLib.ModularHeight
