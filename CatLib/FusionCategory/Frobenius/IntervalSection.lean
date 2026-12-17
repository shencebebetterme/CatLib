/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:43:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClosedIntegral
public import CatLib.FusionCategory.Frobenius.ReversePeriods

/-! # Functorial closed representatives on the four-point stack -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open groupCohomology Boundary Sphere Representation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {r : ℕ} (A : Rep.{0} ℂ G)


namespace Interval
variable {B : Rep.{0} ℂ (Ordered r 4)} (ω : Interval B)

def Natural : Prop :=
  ∀ f : IntertwiningMap B.ρ B.ρ, Preserves ω.toIntegral ω.toIntegral id
    (MonoidHom.id _) f.toLinearMap

theorem diff (hr : 0 < r) (b : cocycles₁ B) :
    Four.gap B b - ω.value b ∈ Four.ambiguity B := by
  obtain ⟨x,y,hx,hy,he⟩ := ω.primitives b
  have p := primitive_eq b hr (g := Four.zero r) (Four.pair_period r _)
  have q := primitive_eq b hr (g := Four.one r) (Four.pair_period r _)
  refine Submodule.mem_sup.mpr ⟨primitive b r (Four.zero r) - x,?_,
    y - primitive b r (Four.one r),?_,?_⟩
  · change B.ρ _ (_ - _) - (_ - _) = 0
    rw [map_sub,sub_sub_sub_comm,p,hx,sub_self]
  · change B.ρ _ (_ - _) - (_ - _) = 0
    rw [map_sub,sub_sub_sub_comm,hy,q,sub_self]
  · rw [Four.gap_eq,he]; abel

theorem stable (h : ω.Natural) : Four.Stable B (LinearMap.range ω.value) := by
  rintro f _ ⟨b,rfl⟩
  let c : cocycles₁ B := ⟨fun g => f (b g),(mem_cocycles₁_iff _).mpr fun g k => by
    rw [(mem_cocycles₁_iff b).mp b.2,map_add,f.isIntertwining]⟩
  exact ⟨c,(h f b c ⟨0,fun g => by
    change f (b g) - f (b g) = _
    rw [sub_self,map_zero,sub_self]⟩ false true 1).symm⟩

theorem normalization [FiniteDimensional ℂ B] (hr : 0 < r) (ss : B.ρ.IsSemisimpleRepresentation)
    (h : ω.Natural) : ∃ N : Four.Normalization B, ∀ b, N.period b = ω.value b := by
  apply Four.normalize_range ss _ (ω.stable h) (ω.diff hr)
  intro b hb
  have hg : Four.gap B b ∈ Four.ambiguity B :=
    by simpa only [sub_add_cancel] using (Four.ambiguity B).add_mem (ω.diff hr b) hb
  exact ω.exact_zero b ((Four.gap_criterion B hr b).mpr hg) false true 1

end Interval

/-- The four-point part of the canonical section, restricted to a fixed
ambient fiber. We only require naturality for flat maps and for the
permutation interchanging the two ends of the interval. -/
structure Sections (r : ℕ) where
  form : ∀ (f : Ordered r 4 →* G), (pull A f).ρ.IsSemisimpleRepresentation → Interval (pull A f)
  flat : ∀ (f k : Ordered r 4 →* G) (sf : (pull A f).ρ.IsSemisimpleRepresentation) (sk : (pull A k).ρ.IsSemisimpleRepresentation) (u : Module.End ℂ A),
    (∀ g x, u (A.ρ (f g) x) = A.ρ (k g) (u x)) →
    Preserves (form f sf).toIntegral (form k sk).toIntegral id (MonoidHom.id _) u
  swap : ∀ (f k : Ordered r 4 →* G) (sf : (pull A f).ρ.IsSemisimpleRepresentation) (sk : (pull A k).ρ.IsSemisimpleRepresentation) (u : Module.End ℂ A),
    (∀ g x, u (A.ρ (f (Four.turnPair r g)) x) = A.ρ (k g) (u x)) →
    Preserves (form f sf).toIntegral (form k sk).toIntegral Bool.not (Four.turnPair r) u

theorem Sections.natural (S : Sections A r) (f : Ordered r 4 →* G)
    (ss : (pull A f).ρ.IsSemisimpleRepresentation) : (S.form f ss).Natural :=
  fun u => S.flat f f ss ss u.toLinearMap (fun g x =>
    IntertwiningMap.isIntertwining (pull A f).ρ (pull A f).ρ u g x)

end CatLib.Frobenius.Hodge
