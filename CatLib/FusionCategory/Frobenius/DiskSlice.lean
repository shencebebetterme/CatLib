/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:23:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskLoopTwist
public import CatLib.FusionCategory.Frobenius.DiskEndpoints
public import CatLib.FusionCategory.Frobenius.TrianglePresentation

/-! # Existence of a slice homomorphism reduces to the product of the two loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n m l j : ℕ}

open Sphere ColoredBraid

variable {I : Type*} {K : Type} {k : ℕ}
    {w : Fin n → I} {z : Fin m → I}

theorem Order.disk (o : Order w z) (g : stabilizer z) (h : DiskTwist g.val) :
    DiskTwist (o.pull g).val := by
  cases o with
  | braid _ b _ => exact h.conjugate b⁻¹

variable (r : ℕ) (τ : K ≃ I)
    (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e))

local notation "u₀" => joined a b d e
local notation "π" => projection r (stabilizer w)

def atZero : stabilizer u₀ :=
  ⟨loopZero m l j k,show u₀ ∘ endpointPerm _ (loopZero m l j k) = u₀ by
    rw [(zero_twist _ _ _ _).pure]; rfl⟩

def atOne : stabilizer u₀ :=
  ⟨loopOne m l j k,show u₀ ∘ endpointPerm _ (loopOne m l j k) = u₀ by
    rw [(one_twist _ _ _ _).pure]; rfl⟩

def toColored : stabilizer u₀ →* Colored r w :=
  (π).comp (sendBraid τ a b d e o)

local notation "φ" => toColored r τ a b d e o
local notation "x₀" => atZero a b d e
local notation "x₁" => atOne a b d e

theorem toColored_period (g : stabilizer u₀) (h : DiskTwist g.val) :
    φ g ^ r = 1 :=
  projection_period r _ _ (o.disk (relabelBraid τ _ g) h)

theorem zero_period : φ x₀ ^ r = 1 :=
  toColored_period r τ a b d e o _ (zero_twist _ _ _ _)

theorem one_period : φ x₁ ^ r = 1 :=
  toColored_period r τ a b d e o _ (one_twist _ _ _ _)

theorem endpoints_iff (f : Ordered r 4 →* Colored r w) :
    Endpoints τ a b d e o π f ↔
      f (Four.zero r) = φ x₀ ∧ f (Four.one r) = φ x₁ := by
  constructor
  · rintro ⟨x,y,hx,hy,h₀,h₁⟩
    rw [show x = x₀ from Subtype.ext hx] at h₀
    rw [show y = x₁ from Subtype.ext hy] at h₁
    exact ⟨h₀,h₁⟩
  · exact fun h => ⟨x₀,x₁,rfl,rfl,h⟩

theorem unique_slice_iff :
    (∃! f : Ordered r 4 →* Colored r w, Endpoints τ a b d e o π f) ↔
      φ (x₀ * x₁) ^ r = 1 := by
  rw [map_mul]
  constructor
  · rintro ⟨f,h,_⟩
    exact ((Four.triangle_iff r _ _).mp
      ⟨f,(endpoints_iff r τ a b d e o f).mp h⟩).2.2
  · intro h
    obtain ⟨f,hf,u⟩ := Four.hom_of_triangle _ _
      (zero_period r τ a b d e o) (one_period r τ a b d e o) h
    exact ⟨f,(endpoints_iff r τ a b d e o f).mpr hf,
      fun g hg => u g ((endpoints_iff r τ a b d e o g).mp hg)⟩

end CatLib.Frobenius.Disk
