/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:14:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedDetection
public import CatLib.FusionCategory.Frobenius.FiveGeometry

/-! # Both disk obligations from transport of the diagonal coefficient system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology Sphere Boundary
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "N" => ribbonTwistLevel r
local notation "τ" => Equiv.symm (Fintype.equivFin (SimpleClass M))

def Equipped : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
    ∀ a, Prepared κ ((onDiagonal M r w).dual.comp (Disk.Cuts.chartMap N w a))

theorem chart_one {J : Type*} (l : ℕ) (u : Fin n → J) :
    Disk.Cuts.chartMap l u 1 = orderedMap l u := by
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := projection_surjective l _ z
  have e : Disk.Cuts.reorderPure 1 x = x := by
    apply Subtype.ext
    change 1 * x.val * (1 : GroupOn n)⁻¹ = _
    rw [one_mul,inv_one,mul_one]
  change orderedMap l u (projection l _ (Disk.Cuts.reorderPure 1 x)) = _
  rw [e]

theorem disk_inputs (a : WeightedOrdered N n) (h : Equipped M r w) :
    (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation ∧
    DiskDetection M r w ∧ Disk.SliceSemisimple τ (onDiagonal M r w) ∧
    Disk.FivePeriods τ (onDiagonal M r w) := by
  obtain ⟨ℓ,hℓ,κ,t⟩ := h
  obtain ⟨S,f,k⟩ := all_markings a (ribbonTwistLevel_pos r) t
  refine ⟨?_,fun q z => (k 1).detect q (Disk.Cuts.pairs τ q z),slices τ k,
    five_periods τ (ribbonTwistLevel_pos r) k⟩
  rw [← chart_one]
  exact (k 1).semi

theorem disk_geometry (a : ∀ n, 5 ≤ n → WeightedOrdered N n)
    (h : ∀ n, 5 ≤ n → ∀ w : Fin n → SimpleClass M, Equipped M r w) :
    DiskGeometry M r ∧ HighSemisimple M := by
  obtain ⟨C,cat,fus,br,e,hl,⟨hb⟩,⟨hi⟩⟩ := exists_small_braided (FusionProduct ℂ M M)
  constructor
  · refine ⟨C,cat,fus,br,e,hl,hb,hi,0,?_⟩
    intro n w hn _
    obtain ⟨_,det,s,per⟩ := disk_inputs M r w (a n hn) (h n hn w)
    exact ⟨det,s,Disk.relations_of_five Q e τ N (onDiagonal M r w) (project_action M r w)
      (pulledTwist e.inverse (reverseProductTwist ℂ M r))
      (model_twist Q e τ _ (reverseProductTwist_colors ℂ M r))
      (ribbonTwistLevel_pos r) per⟩
  · apply colored_semisimple M r
    refine ⟨5,?_⟩
    intro n w hw
    have hu : content w (fusionUnitClass ℂ) ≤ n :=
      (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin n))
    have hn := (hw _).trans hu
    exact (disk_inputs M r w (a n hn) (h n hn w)).1

end Association

end CatLib.Frobenius.Growth
