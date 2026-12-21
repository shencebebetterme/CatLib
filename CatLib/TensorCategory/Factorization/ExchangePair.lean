/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:50:39 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ExchangeTranslations
public import CatLib.TensorCategory.Module.ExtensionPair
public import CatLib.TensorCategory.Module.TransportMark

/-! # The marked slice and its free generating family after exchange -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor

variable {k : Type v} [Field k] {C A : Type*} [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]

open DualModuleCategory MonoidalLeftAction
open scoped CategoryTheory.Prod
variable {B N W L : Type*} [Category.{v} B] [Category.{v} N] [Category.{v} W]
    [Category.{v} L] [MonoidalCategory B]
    [Abelian N] [Linear k N] [Abelian W] [Linear k W]
    [MonoidalLeftAction B N] [MonoidalLeftAction B W]
    (Z : Diagram k Cᴹᵒᵖ A)
    (b : Z.middle ⥤ DualModuleCategory B N k) [b.Monoidal]
    (G : A ⥤ DualModuleCategory B N k)
    (s : Z.first ⋙ b ≅ G)
local notation "R" => RightExactModuleFunctor B N W k
local notation "H" => reversedFunctor b
local notation "J" => firstFactor (RelativeSequence.DualModel.oppositeEndpoint k A)
local notation "K" => (J) ⋙ reversedFunctor Z.first

include s in
/-- The second factor in the reversed diagram gives exactly the
precomposition pair, naturally in the parameter and the dual object. -/
theorem Diagram.exchangePair (V : L ⥤ R) :
    letI := RestrictAction.action (H) (R)
    letI := RestrictAction.action (K) (R)
    Nonempty (FreeModulePresentation.pair Aᴹᵒᵖ V ≅
      ((unmopFunctor A).prod (𝟭 L)) ⋙ ExtensionLift.pair G V) := by
  let := RestrictAction.action (H) (R)
  let := RestrictAction.action (K) (R)
  obtain ⟨e,_⟩ := firstFactor_identity k A
  let d := unmopFunctor A ⋙ (Z.first ⋙ b) ⋙ unmopFunctor _
  let u : (J) ⋙ d ≅ unmopFunctor A ⋙ G ⋙ unmopFunctor _ :=
    Functor.isoWhiskerRight e d ≪≫ d.leftUnitor ≪≫
      Functor.isoWhiskerLeft (unmopFunctor A) (Functor.isoWhiskerRight s (unmopFunctor _))
  let a := Functor.isoWhiskerRight (NatIso.prod u (Iso.refl V))
    (Functor.uncurry.obj (RightExactModuleFunctor.composition k B N N W).flip)
  exact ⟨a⟩

end CatLib.FiniteFactorization
