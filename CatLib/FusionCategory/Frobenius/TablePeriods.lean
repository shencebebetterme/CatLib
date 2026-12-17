/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:50:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskTable
public import CatLib.FusionCategory.Frobenius.SliceTransport

/-! # From compatible choices on a finite list of slices to all periods -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open groupCohomology Boundary Sphere

variable (t : BraidingTwist C) (c : I → ℕ)
    {r : ℕ} {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V)

local notation "B" => total (⨁ F)
variable (p : PivotalStructure C) (hr : 0 < r)

include hr in
theorem coordinates_of_value (u : FieldFour F) (ξ : LocalPeriod F p c)
    (hξ : ∀ a b d e v, ξ.value (putFour F a b d e v) = u a b d e v)
    (f : Ordered r 4 →* G) (b' : cocycles₁ (Rep.of σ.dual))
    (hd : OnDisks F t c σ f b' u) :
    Coordinates B (indTwist t (B ⊗ B)) (ξ.extend F p).integral b' f := by
  obtain ⟨n,m,l,j,a,b,d,e,z,hc,h₀,h₁,N,hN⟩ := hd
  subst c
  apply (chart F a b d e p t σ f z h₀ h₁).coordinates hr N b' ξ
  apply match_pieces F a b d e p t σ f z h₀ h₁ b' ξ.value N
  intro v
  exact (hξ (idx a) (idx b) (idx d) (idx e) _).trans (hN v)

namespace Table
variable {F t c σ} {D : Clutching (Ordered r)} {n : ℕ} {base : Ordered r n →* G}
    (L : Table F t c σ D base)

/-- Simultaneous choices for the table of periods. Each individual choice
exists by semisimplicity, but the pentagon couples different slices. -/
def Coherent : Prop :=
  ∀ b : cocycles₁ (Rep.of σ.dual), ∃ N : L.Choices, Pentagon F p (L.values hr N b)

theorem periods [FiniteDimensional ℂ V] (det : Detects D base (Rep.of σ.dual))
    (ss : (pull (Rep.of σ.dual) base).ρ.IsSemisimpleRepresentation)
    (h : L.Coherent p hr) : HasPeriods F p t c D base (Rep.of σ.dual) := by
  intro b'
  obtain ⟨N,hN⟩ := h b'
  obtain ⟨ξ,hξ⟩ := localPeriod F p c (L.values hr N b') hN (L.separate hr N b' det ss)
  refine ⟨ξ.extend F p,fun k hk => ?_⟩
  obtain ⟨a,b,d,e,h,g,hg⟩ := L.cover k hk
  exact (coordinates_of_value F t c σ p hr _ ξ hξ _ b' (L.onDisks hr N b' a b d e h)).changePath g hg

end Table
end CatLib.Frobenius.Disk
