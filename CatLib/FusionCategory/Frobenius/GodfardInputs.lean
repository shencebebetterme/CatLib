/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:51:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChamberCancellation
public import CatLib.FusionCategory.Frobenius.NormalizedBoundary
public import CatLib.FusionCategory.Frobenius.FiveGeometry

/-! # Godfard's inputs and the vanishing of high-content first cohomology -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open CategoryTheory Sphere Boundary Disk.Slots
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- [15, Thm. 1.1], pure braid part on a repeated object. -/
def PureBraids : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M], PureSplitting M

/-- [15, §2] and [16, Thm. 4.27, Rem. 5.4], restricted to the
genus-zero charts. This is uniform in the coefficient system. -/
def CanonicalSection : Prop :=
  ∀ {I : Type 1} {n : ℕ} (w : Fin n → I) (r : ℕ), 5 ≤ n → 0 < r →
    ∀ (A : Rep.{0} ℂ (Colored r w)) [FiniteDimensional ℂ A],
      (pull A (orderedMap r w)).ρ.IsSemisimpleRepresentation → Hodge.CanonicalForms A

theorem braid_semisimplicity (h : PureBraids) : Palcoux.BraidSemisimplicity :=
  fun M _ _ _ _ _ => braid_iff_pure.mpr (h M)

end CatLib.Frobenius.External

namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r


open External
local notation "τ" => Equiv.symm (Fintype.equivFin (SimpleClass M))

theorem cut_data (ss : Disk.Slots.PureSplitting (FusionProduct ℂ M M))
    (sec : CanonicalSection) (inj : NormalizedBoundary) :
    BoundaryDetection M r ∧ FiveCutPeriods M r := by
  have both (n : ℕ) (w : Fin n → SimpleClass M) (hn : 5 ≤ n) :
      Disk.Cuts.BoundaryInjection (coefficients M r w) ∧
      Disk.FivePeriods τ (onDiagonal M r w) := by
    let : FiniteDimensional ℂ (coefficients M r w) :=
      inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ (space Q w)))
    have h := semisimple_of_pure M r w ss
    have hr := ribbonTwistLevel_pos r
    exact ⟨boundary_injection inj hr h,
      Hodge.five_of_canonical hr (sec w N hn hr _ h.ordered)
        (Disk.Cuts.Semisimple.slices τ _ h)⟩
  exact ⟨⟨0,fun n w hn _ => (both n w hn).1⟩,⟨0,fun n w hn _ => (both n w hn).2⟩⟩

theorem high_of_godfard (modular : r.IsModular ℂ) (pure : PureBraids)
    (sec : CanonicalSection) (inj : NormalizedBoundary) :
    HighVanishing M r ∧ HighSemisimple M := by
  have ss := Palcoux.pure_of_braid (braid_semisimplicity pure) M r modular
  obtain ⟨hd,hp⟩ := cut_data M r ss sec inj
  obtain ⟨geo,h⟩ := disks_of_cuts M r (cuts_of_pure M r ss hd (coherent_of_five M r hp))
  exact ⟨high_of_disks M r modular geo,h⟩

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere External

theorem proposition41_of_godfard (eg : ConfigurationIntegrality)
    (pure : PureBraids) (sec : CanonicalSection) (inj : NormalizedBoundary) :
    Proposition41 := by
  apply highPure_iff.mp
  intro M _ _ _ _ r hr
  let : BraidedFusionCategory ℂ M := @BraidedFusionCategory.ofExisting ℂ _ M _ _ _
  obtain ⟨van,ss⟩ := high_of_godfard M r hr pure sec inj
  exact high_characters M r eg van ss

end CatLib.Frobenius.Palcoux
