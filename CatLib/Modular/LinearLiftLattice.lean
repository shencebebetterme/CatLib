/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:34:53 +08:00
-/
module

public import CatLib.Modular.LinearLift
public import CatLib.NumberTheory.IndicatorNumberField
public import CatLib.RepresentationTheory.LatticeReduction

/-! # Integral models and reductions of the torus action

At the exact linear level the modular action descends to a finite group
over a cyclotomic field. The orbit of the simple-channel coordinate
vectors provides an invariant lattice over its ring of integers.
-/

@[expose] public section
open CategoryTheory Matrix Module
open scoped Classical MatrixGroups NumberField

namespace CatLib

section

variable {H K ι : Type*} [Group H] [Field K] [Fintype ι] [DecidableEq ι]
local notation "V" => ι → K

/-- The action on simple-channel vectors, in column conventions. -/
noncomputable def channelAction (π : H →* GL ι K) : H →* ((V) ≃ₗ[K] (V)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp π)

@[simp]
theorem channelAction_apply (π : H →* GL ι K) (g : H) (x : V) :
    channelAction π g x = (π g).val *ᵥ x := rfl

/-- The lattice spanned over the number ring by all simple-channel translates. -/
noncomputable def channelLattice (π : H →* GL ι K) : Submodule (𝓞 K) (V) :=
  (channelAction π).orbitSpan (𝓞 K) (Pi.basisFun K ι)

theorem image_channelLattice (π : H →* GL ι K) (g : H) :
    (channelAction π) g '' (channelLattice π : Set (V)) = channelLattice π :=
  (channelAction π).image_orbitSpan (𝓞 K) (Pi.basisFun K ι) g

/-- A single lattice for all ideals in the number ring. -/
def HasIntegralChannelModel (π : H →* GL ι K) : Prop :=
  let L := channelLattice π
  Submodule.IsLattice K L ∧
    (∀ g, (channelAction π) g '' (L : Set (V)) = L) ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (channelAction π).HasFiniteReduction L I

theorem integral_channel_model [NumberField K] [Finite H] (π : H →* GL ι K) :
    HasIntegralChannelModel π := by
  let τ := channelAction π
  have : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  let b := Pi.basisFun K ι
  have hL : Submodule.IsLattice K (channelLattice π) := τ.orbitSpan_isLattice (𝓞 K) b
  exact ⟨hL,image_channelLattice π,τ.finite_reduction (image_channelLattice π)⟩

end

namespace FusionCenter
open ModularGroup CongruenceProjection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver k r hm)
local notation "n" => orderOf (ρ T)
local notation "K" => indicatorValueField k n
local notation "H" => SL(2, ZMod n)
local notation "ι" => SimpleClass C
include hρ

/-- Every linear lift of the ribbon action admits a stable full lattice in
its exact level model. Modulo every nonzero ideal the finite modular group
still acts on a free module of rank the number of simple channels. -/
theorem ribbon_linearLift_integral_model :
    ∃ π : H →* GL ι K, (∀ g i j, (π (reduction n g) i j : k) = ρ g i j) ∧
      HasIntegralChannelModel π := by
  have hn := ribbon_linearLift_order_pos k r hm ρ hρ
  have : NeZero n := ⟨hn.ne'⟩
  have : NumberField K := indicatorValueField_numberField k hn
  obtain ⟨π,hπ,_⟩ := ribbon_linearLift_model k r hm ρ hρ
  exact ⟨π,hπ,integral_channel_model π⟩

end FusionCenter
end CatLib
