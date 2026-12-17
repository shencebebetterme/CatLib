/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:29:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskInertia
public import CatLib.FusionCategory.Frobenius.DiskSlots

/-! # The chart associated with four finite words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory MonObj Limits ColoredBraid BraidCoinvariants
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)
local notation "P" => IndTensor.pair


open IndAlgebra Dilation
variable (F : I → C) [HasBiproduct F] {n m l j : ℕ}
    (a : Fin n → I) (b : Fin m → I) (d : Fin l → I) (e : Fin j → I)

variable (p : PivotalStructure C) (t : BraidingTwist C)
    {r : ℕ} {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (f : Sphere.Ordered r 4 →* G)

local notation "α₄" => middle t (word F a) (word F b) (word F d) (word F e)
local notation "β₄" => first t (word F a) (word F b) (word F d) (word F e)

/-- Once the two central motions are identified in finite disk
coordinates, the chart into chains is determined. -/
def chart (z : V ≃ₗ[ℂ] (𝟙_ C ⟶ fourSource F a b d e))
    (h₀ : ∀ v, z (σ (f (Sphere.Four.zero r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ α₄) ≫ (fourSystem F a b d e).quotient)
    (h₁ : ∀ v, z (σ (f (Sphere.Four.one r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ β₄) ≫ (fourSystem F a b d e).quotient) :
    Chart F p t (content a + content b + content d + content e) σ f where
  toChains := (fourChains F a b d e).comp z.toLinearMap
  degree := fun v => fourChains_degree F a b d e p (z v)
  middle := by
    intro v
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [fourChains_factor,h₀,← fourChains_factor,fourChains_eq,fourChains_eq,Functor.map_comp,
      Category.assoc,Category.assoc]
    unfold fourPoint
    rw [twist_middle]
  last := by
    intro v
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [fourChains_factor,h₁,← fourChains_factor,fourChains_eq,fourChains_eq,Functor.map_comp,
      Category.assoc,Category.assoc]
    unfold fourPoint
    rw [twist_first]

open Sphere.Four groupCohomology Boundary

variable (z : V ≃ₗ[ℂ] (𝟙_ C ⟶ fourSource F a b d e))

/-- A slice comparison can be tested on the four individual disk
quotients. It suffices to have a single compatible choice of period
representative, independently of which projection is used to test it. -/
theorem match_pieces (h₀ : ∀ v, z (σ (f (Sphere.Four.zero r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ α₄) ≫ (fourSystem F a b d e).quotient)
    (h₁ : ∀ v, z (σ (f (Sphere.Four.one r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ β₄) ≫ (fourSystem F a b d e).quotient)
    (b' : cocycles₁ (Rep.of σ.dual)) (ξ : Module.Dual ℂ (Hochschild.ChainsThree (total (⨁ F))))
    (N : Normalization (pull (Rep.of σ.dual) f))
    (h : ∀ v, ξ (fourPieces F a b d e (z v ≫ (fourSystem F a b d e).quotient)) =
      N.period (restrict b' f) v) (M : Normalization (pull (Rep.of σ.dual) f)) :
    M.proj (ξ.comp (chart F a b d e p t σ f z h₀ h₁).toChains) = M.period (restrict b' f) := by
  have he : ξ.comp (chart F a b d e p t σ f z h₀ h₁).toChains =
      (N.period (restrict b' f) : Module.Dual ℂ V) := by
    apply LinearMap.ext
    intro v
    change ξ (fourChains F a b d e (z v)) = _
    rw [fourChains_factor,h]
  rw [he]
  have hd := M.kill _ (N.diff (gap _ (restrict b' f)))
  rw [map_sub,sub_eq_zero] at hd
  exact hd.symm

end CatLib.Frobenius.Disk
