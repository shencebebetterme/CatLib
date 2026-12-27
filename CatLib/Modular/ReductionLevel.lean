/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:49:52 +08:00
-/
module

public import CatLib.Modular.LinearLiftLattice
public import CatLib.RepresentationTheory.ReductionKernel

/-! # Exact level of sufficiently deep reductions

Reduction of the torus action along powers of any proper ideal eventually
preserves the entire complex kernel, hence also the exact congruence level.
-/

public section
open CategoryTheory Matrix Module Filter
open scoped Classical MatrixGroups NumberField
namespace CatLib

theorem eventually_ker_channelAction {H K ι : Type*} [Group H] [Finite H]
    [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (π : H →* GL ι K) {I : Ideal (𝓞 K)} (hi : I ≠ ⊤) :
    let τ := (channelAction π).onLattice (image_channelLattice π)
    ∀ᶠ m : ℕ in atTop, (τ.modIdeal (I ^ m)).ker = π.ker := by
  have hL := (integral_channel_model π).1
  have := IsTorsionFree.trans_faithfulSMul (𝓞 K) K (ι → K)
  have h := (channelAction π).eventually_ker_onLattice (image_channelLattice π) hi
  have e : (channelAction π).ker = π.ker := by
    unfold channelAction
    exact (MonoidHom.ker_comp_of_injective _ _
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)).injective).trans
        (MonoidHom.ker_comp_of_injective π _ Matrix.GeneralLinearGroup.toLin.injective)
  simpa only [e] using h

section
open CongruenceProjection
variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ρ : SL(2, ℤ) →* GL ι k)
    (π : SL(2, ZMod n) →* GL ι (indicatorValueField k n))

/-- The finite congruence model keeps the exact kernel and the level after deep reduction. -/
def HasStableReductionLevel : Prop :=
  ∀ I : Ideal (𝓞 (indicatorValueField k n)), I ≠ ⊤ →
    let τ := (channelAction π).onLattice (image_channelLattice π)
    ∀ᶠ m : ℕ in atTop, let σ := (τ.modIdeal (I ^ m)).comp (reduction n)
    σ.ker = ρ.ker ∧ ∀ a, CongruenceSubgroup.Gamma a ≤ σ.ker ↔ n ∣ a

theorem stable_reduction_level [NeZero n]
    (hπ : ∀ g i j, (π (reduction n g) i j : k) = ρ g i j)
    (hl : ∀ a, CongruenceSubgroup.Gamma a ≤ ρ.ker ↔ n ∣ a) : HasStableReductionLevel ρ π := by
  have : NumberField (indicatorValueField k n) := indicatorValueField_numberField k (NeZero.pos n)
  have he : π.ker.comap (reduction n) = ρ.ker := by
    ext g
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker]
    rw [← map_one π, ← map_one ρ]
    have h₁ := hπ 1
    rw [map_one] at h₁
    constructor
    · intro e
      ext i j
      rw [← hπ, e, h₁]
    · intro e
      ext i j
      exact (hπ g i j).trans ((congrArg (fun u => (u : GL ι k) i j) e).trans (h₁ i j).symm)
  intro I hI
  refine (eventually_ker_channelAction π hI).mono fun m hm => ?_
  dsimp only
  rw [← MonoidHom.comap_ker, hm, he]
  exact ⟨rfl, hl⟩

end

namespace FusionCenter
open ModularGroup CongruenceProjection

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver k r hm)
local notation "n" => orderOf (ρ T)
local notation "K" => indicatorValueField k n
include hρ

theorem ribbon_linearLift_reduction_level :
    ∃ π : SL(2, ZMod n) →* GL (SimpleClass C) K,
      (∀ g i j, (π (reduction n g) i j : k) = ρ g i j) ∧ HasIntegralChannelModel π ∧
      HasStableReductionLevel ρ π := by
  have : NeZero n := ⟨(ribbon_linearLift_order_pos k r hm ρ hρ).ne'⟩
  obtain ⟨π,hπ,h⟩ := ribbon_linearLift_integral_model k r hm ρ hρ
  exact ⟨π,hπ,h,stable_reduction_level ρ π hπ (ribbon_linearLift_gamma_le_ker_iff k r hm ρ hρ)⟩

end FusionCenter
end CatLib
