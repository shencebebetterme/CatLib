/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:46:51 +08:00
-/
module

public import CatLib.Modular.LinearLiftHermitian
public import CatLib.Modular.LinearLiftDenominators
public import CatLib.Modular.CyclotomicChannelBasis
public import CatLib.LinearAlgebra.LatticeBasis

/-! # Global integral bases at prime-power linear level

At prime-power level a basis over the full ring of integers recovers
both the integral lattice and the field of definition in complex
simple-channel coordinates. The action and the Hermitian pairing use
the same lattice as the reductions at all ideals.
-/

@[expose] public section
open CategoryTheory Matrix Module Submodule
open scoped Classical MatrixGroups NumberField
namespace CatLib

section
variable {H ι : Type*} [Group H] [Fintype ι] [DecidableEq ι] {m : ℕ}
local notation "K" => indicatorValueField ℂ m

/-- Simultaneous integral and rational bases in complex coordinates. -/
def HasFreeChannelModel (π : H →* GL ι K) : Prop :=
  let f := (Algebra.linearMap K ℂ).compLeft ι
  Nonempty (Basis ι (𝓞 K) (channelLattice π)) ∧
  ∃ b : Basis ι ℂ (ι → ℂ),
    span (𝓞 K) (Set.range b) = (channelLattice π).map (f.restrictScalars (𝓞 K)) ∧
    span K (Set.range b) = LinearMap.range f

theorem HasIntegralChannelModel.free_of_prime_power [Finite H] {π : H →* GL ι K}
    (h : HasIntegralChannelModel π) {p a : ℕ} [Fact p.Prime] (he : m = p ^ (a + 1))
    (hi : ∀ g i j, (π g i j : ℂ) ∈ integralAway m) : HasFreeChannelModel π := by
  have hm : 0 < m := he.symm ▸ pow_pos (Fact.out : p.Prime).pos _
  have : NeZero m := ⟨hm.ne'⟩
  have : NumberField K := indicatorValueField_numberField ℂ hm
  have : IsCyclotomicExtension {p ^ (a + 1)} ℚ K := by
    rw [← he]
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ m
    exact indicatorValueField_isCyclotomicExtension hζ
  have hL := h.1
  obtain ⟨b⟩ := channelLattice_basis_of_integralAway π (p := p) (a := a)
    (fun g i j => he ▸ hi g i j)
  exact ⟨⟨b⟩,IsLattice.simultaneous_basis ℂ b⟩

end

namespace FusionCenter
open ModularGroup CongruenceProjection

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)
local notation "n" => orderOf (ρ T)
include hρ

/-- Global freeness, invariant integral pairing, and all finite reductions
for the same prime-power torus representation. -/
theorem ribbon_linearLift_free_of_prime_power {p a : ℕ} [Fact p.Prime]
    (he : n = p ^ (a + 1)) :
    ∃ π : SL(2, ZMod n) →* GL (SimpleClass C) (indicatorValueField ℂ n),
      (∀ g i j, (π (reduction n g) i j : ℂ) = ρ g i j) ∧
      HasIntegralHermitianModel π ∧ HasFreeChannelModel π := by
  have : NeZero n := ⟨(ribbon_linearLift_order_pos ℂ r hm ρ hρ).ne'⟩
  obtain ⟨π,hπ,hi⟩ := ribbon_linearLift_hermitian_model r hm ρ hρ
  refine ⟨π,hπ,hi,hi.1.free_of_prime_power he ?_⟩
  intro h i j
  obtain ⟨g,rfl⟩ := reduction_surjective n h
  rw [hπ g]
  exact ribbon_linearLift_mem_integralAway r hm ρ hρ (ribbon_linearLift_level_dvd ℂ r hm ρ hρ) g i j

end FusionCenter
end CatLib
