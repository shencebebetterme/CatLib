/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:27:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformChambers
public import CatLib.FusionCategory.Frobenius.WeightedDiskGeometry

/-! # Uniform ordered sections on all diagonal ribbon coefficients -/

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

/-- Construct a family of scalar functionals before any ribbon category
or coefficient representation has been chosen. -/
abbrev SectionFamily := ∀ r : ℕ, Hodge.Weighted.Weights (Ordered r 4)

def AllRecurrent (μ : SectionFamily) : Prop :=
  ∀ (r n : ℕ), 0 < r → 0 < n →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ (Ordered r n) V), τ.IsSemisimpleRepresentation →
        RecurrentPlaces τ → Chambers (μ r) τ

theorem recurrent_sections (u : ∀ r, 0 < r → UniformOrdered r) :
    ∃ μ : SectionFamily, AllRecurrent μ := by
  have m (r : ℕ) : ∃ w : Hodge.Weighted.Weights (Ordered r 4), ∀ n, 0 < r → 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), τ.IsSemisimpleRepresentation →
          RecurrentPlaces τ → Chambers w τ := by
    by_cases h : 0 < r
    · obtain ⟨w,t⟩ := (u r h).recurrent h
      exact ⟨w,fun n _ => t n⟩
    exact ⟨0,fun _ p => (h p).elim⟩
  exact Classical.axiomOfChoice m

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "N" => ribbonTwistLevel r

/-- Bounded coefficients for the action and its two recouplings suffice
at every marking of the dual diagonal system. -/
theorem diagonal_recurrent (a : OrderedWeights) (hn : 0 < n) (x : GroupOn n) :
    let τ := (onDiagonal M r w).dual.comp (Disk.Cuts.chartMap N w x)
    Representation.IsSemisimpleRepresentation τ ∧ RecurrentPlaces τ := by
  let R := Cable.ofSlides (reverseProductTwist ℂ M r) (product_slides ℂ M r)
  obtain ⟨S,m,t⟩ := Cable.preparation_bounds (F := Q) (onDiagonal M r w) (project_action M r w)
    (ribbonTwistLevel_pos r) R (reverseProductTwist_colors ℂ M r)
    (Cable.mixed_splitting a.pentagons R)
  have e := a _ n (ribbonTwistLevel_pos r) hn
  obtain ⟨ℓ,_,κ,v⟩ := BoundedPlace.finite S m
  refine ⟨((prepared_iff e (ribbonTwistLevel_pos r)).mp (t ℓ κ v x)).1,S,m,?_⟩
  intro p _ j b
  exact ((prepared_iff e (ribbonTwistLevel_pos r)).mp (t p j b x)).2.recurrent

/-- One and the same choice at the twist level works for all words,
including words of different lengths and with different label sets. -/
def DiagonalChambers (μ : SectionFamily) : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (T : RibbonStructure C) {m : ℕ}, 0 < m →
      ∀ (v : Fin m → SimpleClass C) (x : GroupOn m),
        Chambers (μ (ribbonTwistLevel T)) ((onDiagonal C T v).dual.comp
          (Disk.Cuts.chartMap (ribbonTwistLevel T) v x))

theorem AllRecurrent.diagonal {μ : SectionFamily} (h : AllRecurrent μ) (a : OrderedWeights) :
    DiagonalChambers μ := by
  intro C _ _ _ T m hm v x
  obtain ⟨s,u⟩ := diagonal_recurrent C T v a hm x
  exact h _ m (ribbonTwistLevel_pos T) hm _ _ s u

theorem uniform_diagonal (a : ∀ r, 0 < r → UniformOrdered r) :
    ∃ μ : SectionFamily, AllRecurrent μ ∧ DiagonalChambers μ := by
  obtain ⟨μ,h⟩ := recurrent_sections a
  exact ⟨μ,h,h.diagonal fun r _ hr hn => (a r hr).at_length hn⟩

end Association

end CatLib.Frobenius.Growth
