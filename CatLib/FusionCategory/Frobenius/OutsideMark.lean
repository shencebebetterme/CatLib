/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:05:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectiveCover

/-! # Integrality when all ordinary strands are active -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {m : ℕ} {w : Fin (m+1) → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

namespace Profile

local notation "L" => Nat.le_succ m
local notation "σ" => restrict ρ (Nat.le_succ m)

variable (off : Same ρ (m+1) 0)
include off

private theorem reduce (x : ℕ) (hx : x ≤ m+1) : ∃ y ≤ m, Same ρ x y := by
  rcases hx.eq_or_lt with e|l
  · exact ⟨0,Nat.zero_le _,e.symm ▸ off⟩
  exact ⟨x,Nat.le_of_lt_succ l,fun _ _ => rfl⟩

theorem outside_cover (g : stabilizer w) (pg : endpointPerm _ g.val = 1) :
    ∃ y, Scalar (ρ (g*(sectionMap (Nat.le_succ m) w y)⁻¹)) := by
  let f := (projectiveAction ρ).comp (sectionMap L w)
  let u := (projectiveAction ρ).comp (Pure w).subtype
  suffices ⊤ ≤ f.range.comap u by
    obtain ⟨y,e⟩ := this (Subgroup.mem_top (⟨g,pg⟩ : Pure w))
    exact ⟨y,(projective_eq ρ).mp e.symm⟩
  apply Motion.generated
  intro x y _
  obtain ⟨a,ha,ea⟩ := reduce ρ off x (by omega)
  obtain ⟨b,hb,eb⟩ := reduce ρ off y (by omega)
  refine ⟨arc (colors L w) a b,?_⟩
  change projectiveAction ρ (sectionMap L w (arc _ a b)) = edge ρ x y
  rw [insert_arc L ha hb,eb x (by omega),symm ρ x,ea b (by omega),symm ρ b a]
  rfl

theorem same_of_restrict {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (e : Same σ a b) :
    Same ρ a b := by
  intro t ht
  obtain ⟨s,hs,es⟩ := reduce ρ off t ht
  have q := e s hs
  rw [restrict_edge ρ L hs ha,restrict_edge ρ L hs hb] at q
  rw [symm ρ t a,es _ (by omega),symm ρ a s,q,symm ρ s b,← es _ (by omega),symm]

theorem active_restriction (active : Active ρ (m+1)) : ¬ Motion.Inactive σ := by
  intro inactive
  have act : Active σ m := fun i hi idle =>
    active i (by omega) (same_of_restrict ρ off (by omega : i ≤ m) hi idle)
  have e := same_of_restrict ρ off le_rfl (Nat.zero_le _) (outside σ act inactive)
  exact active m (by omega) fun t ht => (e t ht).trans (off t ht).symm

end Profile

theorem integralModel_active_strands [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (hn : 5 ≤ m+1) (inf : ¬ FiniteLineOrbit ρ)
    (active : Profile.Active ρ (m+1)) : IntegralModel ρ := by
  by_cases simple : (ordered ρ).IsIrreducible
  case neg => exact integralModel_of_reducible ρ irr q simple (.inl (by omega))
  by_cases off : Motion.Inactive ρ
  case neg => exact integralModel_rank_three_active ρ irr q dim (by omega) inf off
  have e := Profile.outside ρ active off
  have c := Profile.outside_cover ρ e
  apply StrandDescent.model_of_cover ρ _ c irr q _ (by omega)
  apply integralModel_rank_three_active (Profile.restrict ρ (Nat.le_succ m))
    (Profile.restrict_simple ρ _ c simple) (Profile.restrict_quasi ρ _ q) dim (by omega)
    (Profile.restrict_infinite ρ _ c inf)
  exact Profile.active_restriction ρ e active

end CatLib.Frobenius.External
