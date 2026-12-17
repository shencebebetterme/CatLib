/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:21:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StandardCyclic
public import CatLib.FusionCategory.Frobenius.CutGroup

/-! # Five-cut identities for normalized periods on a colored braid representation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open groupCohomology Boundary Sphere
variable {J' : Type*} [Fintype J'] (τ : I ≃ J') {n r : ℕ} {w : Fin n → J'}
    (t : BraidingTwist C) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)

local notation "c" => content w ∘ τ
local notation "A" => Rep.of σ.dual
local notation "f" => standard τ r (w := w)


open ArtinBraid

variable (N : Normalizations τ σ) (b' : cocycles₁ (Rep.of σ.dual))

/-- Evaluate a four-point period in coordinates matching the specified
two loops on the original fiber. -/
def Reads (z : V) (X Y : Colored r w) (t₀ : ℂ) : Prop :=
  ∃ (p : Partition c) (g : Colored r w),
    g * X = p.loop τ (Four.zero r) * g ∧ g * Y = p.loop τ (Four.one r) * g ∧
    t₀ = (N p.first p.second p.third p.last p.active).period
      (restrict b' (standard τ r p.first p.second p.third p.last p.active)) (σ g z)

/-- The five cuts, in order from the final strand. Successive terms
alternately keep their second and their first endpoint. -/
def FiveCuts : Prop :=
  ∀ (a : GroupOn n) (i j k l : ℕ), 0 < i → i < j → j < k → k < l → l < n →
    let T := Cuts.loop r w a
    ∀ (z : V) (t₀ t₁ t₂ t₃ t₄ : ℂ),
    Reads τ σ N b' z (T i k) (T j n) t₀ →
    Reads τ σ N b' z (T i l) (T j n) t₁ →
    Reads τ σ N b' z (T i l) (T k n) t₂ →
    Reads τ σ N b' z (T j l) (T k n) t₃ →
    Reads τ σ N b' z (T j l) (T i k) t₄ →
    t₀ - t₁ + t₂ - t₃ + t₄ = 0

/-- Only braid groups, their representations, and the four-point periods
occur in this compatibility condition. -/
def FivePeriods : Prop :=
  ∀ b' : cocycles₁ A, ∃ N : Normalizations τ σ, Reversible τ σ N ∧ FiveCuts τ σ N b'

end CatLib.Frobenius.Disk
