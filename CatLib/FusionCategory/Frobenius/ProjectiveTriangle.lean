/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:20:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockTraces
public import CatLib.FusionCategory.Frobenius.SphericalTriangle
public import CatLib.FusionCategory.Frobenius.ThreeEqual

/-! # Removing spherical and commuting projective pairs from the trace test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Sphere Boundary DualBlock
open Disk.Slots BraidPadding FusionCenter External Constituent
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace SphericalTriangle
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

abbrev project := (projectiveAction ρ).rangeRestrict

theorem order {x : G} (p : Periodic ρ x) : IsOfFinOrder (project ρ x) := by
  obtain ⟨n,hn,h⟩ := p
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,hn,?_⟩
  rw [← map_pow]
  apply Subtype.ext
  apply Units.ext
  exact (show ρ.linHom ρ (x^n) = 1 by simpa only [mul_one] using Three.adjoint_period h 1)

theorem semisimple {x y : G} (gen : ShortSpan.Generates ρ {x,y})
    (px : Periodic ρ x) (py : Periodic ρ y)
    (s : Small (project ρ x) (project ρ y)) : ρ.IsSemisimpleRepresentation := by
  let p := projectiveAction ρ
  have generate (H : Subgroup p.range) (a : project ρ x ∈ H) (b : project ρ y ∈ H) : ⊤ ≤ H := by
    have t : ⊤ ≤ H.comap (project ρ) := by
      apply gen
      · rintro _ (rfl|rfl)
        · exact a
        exact b
      intro g hg
      have e : project ρ g = 1 := Subtype.ext ((projective_one ρ).mpr hg)
      exact show project ρ g ∈ H by rw [e]; exact H.one_mem
    rintro ⟨_,g,rfl⟩ _
    exact t (Subgroup.mem_top g)
  let : Finite p.range := finite_small generate (order ρ px) (order ρ py) s
  apply semisimple_of_adjoint
  apply fixedLift_of_semisimple
  apply RepresentationTheory.semisimple_of_finite_image
  apply (Set.finite_range (fun z : p.range => z.val.val)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨project ρ g,rfl⟩

end SphericalTriangle

namespace Disk.Slots
variable {M : Type 1} [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) (w : Fin 4 → SimpleClass M)
local notation "F" => SimpleClass.rep (C := M)

include r in
theorem triple_period (i : Fin 2) : Periodic (tripleAction w) (adjacent i) := by
  refine ⟨ribbonTwistLevel r,ribbonTwistLevel_pos r,?_⟩
  change firstAction F w (pureStep w _) = 1
  rw [map_pow]
  exact colored_twist_period r F w (𝟙_ M) _ ((interval_twist 3 i.val 2 (by omega)).add)

def SmallBlock : Prop :=
  SphericalTriangle.Small (SphericalTriangle.project (tripleAction w) (adjacent 0))
    (SphericalTriangle.project (tripleAction w) (adjacent 1))

include r in
theorem split_small_block (h : SmallBlock w) : (tripleAction w).IsSemisimpleRepresentation := by
  apply SphericalTriangle.semisimple _ _ (triple_period r w 0) (triple_period r w 1) h
  intro H hH t
  exact triple_generates H (hH (by simp)) (hH (by simp)) (t total (total_scalar r w))

def RemainingBlockTraces (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] : Prop :=
  ∀ v : Fin 4 → SimpleClass C, ¬ SmallBlock v → ¬ (tripleAction v).IsIrreducible →
    ShortSpan.Separates (tripleAction v) (Set.range adjacent)

include r in
theorem three_iff_remaining_traces : ThreeSplitting M ↔ RemainingBlockTraces M := by
  rw [three_iff_traces r]
  refine ⟨fun h v _ _ => h v,?_⟩
  intro h v
  by_cases small : SmallBlock v
  · exact (ShortSpan.semisimple_iff _ _ (triple_span r v)).mp (split_small_block r v small)
  by_cases simple : (tripleAction v).IsIrreducible
  · apply (ShortSpan.semisimple_iff _ _ (triple_span r v)).mp
    constructor
    intro U
    rcases eq_bot_or_eq_top U with rfl|rfl
    · exact ⟨⊤,isCompl_bot_top⟩
    exact ⟨⊥,isCompl_top_bot⟩
  exact h v small simple

end Disk.Slots
end CatLib.Frobenius
