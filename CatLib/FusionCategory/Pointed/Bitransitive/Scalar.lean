/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:44:11 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Square
public import CatLib.FusionCategory.Pointed.Bitransitive.LineCrossing
public import CatLib.FusionCategory.Pointed.Bitransitive.Cosets

/-! # The scalar determined by a pair of returns to the regular module -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G Γ : Type u} [Field k] [Group G] [Group Γ]
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
local notation "T" => Untwisted k Γ
local notation "V" => Untwisted k G
local notation "W" => (Untwisted k Γ)ᴹᵒᵖ
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "D" => homogeneousLine _ (trivialTwist k Γ)

namespace SubgroupDatum
open MonoidalLeftAction GradedVec.SubgroupAlgebra
open scoped MonoidalLeftAction MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
variable [Finite Γ] (P : SubgroupDatum (trivialTwist k Γ))
local notation "B" => P.alg.X
local notation "ModP" => RightModules P.alg.X
local notation "m" => RightModules.regular P.alg.X

attribute [local instance] Abelian.hasFiniteBiproducts monoidalOppositeLeftAction
local instance : LinearModuleCategory (Untwisted k Γ) (RightModules P.alg.X) k :=
  RightModules.linearModuleCategory k P.alg.X
local instance : Simple (RightModules.regular P.alg.X) := P.regular_simple


theorem square_scalar {X Y : T} {a b : Γ} (ha : a ∈ P.H) (hb : b ∈ P.H) (ab : a*b=b*a)
    (e : X ≅ D a) (d : Y ≅ D b) (f : X ⊙ₗ m ⟶ m) (g : Y ⊙ₗ m ≅ m) :
    let w := P.ψ ⟨a,ha⟩ ⟨b,hb⟩ / P.ψ ⟨b,hb⟩ ⟨a,ha⟩
    ((αₗ X Y (m)).inv ≫ Axes.plain X Y ⊵ₗ m ≫ (αₗ Y X (m)).hom) ≫
      Y ⊴ₗ ((w : k) • f) ≫ g.hom = X ⊴ₗ g.hom ≫ f := by
  intro w
  let := P.regular_simple
  have ret := ((P.return_iff e).mpr ha).some
  let := Simple.of_iso ret
  let F := actionRight (T) (m)
  let J := actionLeft (ModP) Y
  have act : Y ⊴ₗ ((w : k) • f) = (w : k) • (Y ⊴ₗ f) := J.map_smul _ _
  by_cases nf : f = 0
  · rw [act,nf,show Y ⊴ₗ (0 : X ⊙ₗ m ⟶ m) = 0 from J.map_zero _ _]
    simp
  let := isIso_of_hom_simple nf
  have q := (P.square_scaled_iff w ha hb ab e d (asIso f) g).mpr (div_mul_cancel _ _).symm
  change ((αₗ X Y (m)).inv ≫ F.map ((w : k) • Axes.plain X Y) ≫ (αₗ Y X (m)).hom) ≫
      Y ⊴ₗ f ≫ g.hom = _ at q
  rw [F.map_smul] at q
  rw [act]
  simpa only [Linear.smul_comp,Linear.comp_smul] using! q

end SubgroupDatum
end CatLib.TwistedGradedVec
