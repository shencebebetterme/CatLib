/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:39:11 +08:00
-/
module

public import CatLib.Modular.LinearLiftLattice
public import CatLib.Modular.UnitaryLift
public import CatLib.NumberTheory.LatticeHermitian
public import CatLib.FusionCategory.Indicators.HigherIndicator

/-! # An invariant integral Hermitian pairing for the torus

The finite congruence action over the level field preserves the standard
Hermitian pairing in the distinguished complex embedding. One common
square multiplier suffices on the integral lattice at every group element.
-/

@[expose] public section
open CategoryTheory Matrix Module
open scoped Classical MatrixGroups NumberField

namespace CatLib

section
variable {H ι : Type*} [Group H] [Fintype ι] [DecidableEq ι] {m : ℕ}
local notation "K" => indicatorValueField ℂ m

/-- The same lattice admits all finite reductions and a rescaling of the
ordinary complex Hermitian pairing with values in its ring of integers. -/
def HasIntegralHermitianModel (π : H →* GL ι K) : Prop :=
  let L := channelLattice π
  HasIntegralChannelModel π ∧
    ∃ d : ℤ, d ≠ 0 ∧
      (∀ x ∈ L, ∀ y ∈ L,
        scaledChannelPairing d x y ∈ K ∧ IsIntegral ℤ (scaledChannelPairing d x y)) ∧
      (∀ g x y, scaledChannelPairing d (channelAction π g x) (channelAction π g y) =
        scaledChannelPairing d x y)

theorem HasIntegralChannelModel.hermitian (hm : 0 < m) {π : H →* GL ι K}
    (h : HasIntegralChannelModel π)
    (hu : ∀ g, ((π g).val.map (fun z : K => (z : ℂ))) ∈ Matrix.unitaryGroup ι ℂ) :
    HasIntegralHermitianModel π := by
  have : NumberField K := indicatorValueField_numberField ℂ hm
  have hL := h.1
  obtain ⟨d,hd,hi⟩ := exists_integral_channel_pairing hL.fg (fun _ => conj_mem_indicatorValueField)
  refine ⟨h,d,hd,hi,fun g x y => ?_⟩
  have he (v : ι → K) :
      (fun i => (channelAction π g v i : ℂ)) =
        ((π g).val.map (fun z : K => (z : ℂ))) *ᵥ fun i => (v i : ℂ) := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  exact scaledChannelPairing_unitary d x y (hu g) (he x) (he y)

end

namespace FusionCenter
open ModularGroup CongruenceProjection
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)
local notation "n" => orderOf (ρ T)
include hρ

theorem ribbon_linearLift_hermitian_model :
    ∃ π : SL(2, ZMod n) →* GL (SimpleClass C) (indicatorValueField ℂ n),
      (∀ g i j, (π (reduction n g) i j : ℂ) = ρ g i j) ∧ HasIntegralHermitianModel π := by
  have hn := ribbon_linearLift_order_pos ℂ r hm ρ hρ
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨π,hπ,hi⟩ := ribbon_linearLift_integral_model ℂ r hm ρ hρ
  refine ⟨π,hπ,hi.hermitian hn fun g => ?_⟩
  obtain ⟨g,rfl⟩ := reduction_surjective n g
  have he : ((π (reduction n g)).val.map (fun z : indicatorValueField ℂ n => (z : ℂ))) =
      (ρ g).val := Matrix.ext (hπ g)
  rw [he]
  exact ribbon_linearLift_unitary r hm ρ hρ g

end FusionCenter
end CatLib
