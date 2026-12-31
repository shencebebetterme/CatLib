/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:10:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticCriterion

/-! # Ordered tests on powers and summands
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Axes Module groupCohomology Growth Growth.Association Growth.Association.Move Growth.Torus
open Sphere Hodge Hodge.Weighted External External.Companion External.Companion.Weights
variable {r n : ℕ} {G V W D : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype D]
    {ρ : Representation ℂ G V} {A : Representation ℂ (Ordered r n) V}
    {B : Representation ℂ (Ordered r n) W}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {Q : Packets n}

def piece (b : cocycles₁ (Rep.of (copies ρ D))) (j : D) : cocycles₁ (Rep.of ρ) :=
  ⟨fun g => b g j,(mem_cocycles₁_iff _).mpr fun g h =>
    congrFun ((mem_cocycles₁_iff b).mp b.2 g h) j⟩

omit [Fintype D] in
theorem copies_detect {J : Type} {E : J → Set G} (a : Detection E ρ) :
    Detection E (copies ρ D) := by
  intro b u
  have h (j : D) := (H1π_eq_zero_iff (piece b j)).mp
    (a (piece b j) (fun i => by
      obtain ⟨v,e⟩ := u i
      exact ⟨v j,fun g m => congrFun (e g m) j⟩))
  choose v e using h
  exact (H1π_eq_zero_iff b).mpr ⟨v,funext fun g => funext fun j => congrFun (e j) g⟩

omit [Fintype D] in
theorem copies_fan (a : FanDetection A) : FanDetection (copies A D) :=
  (fan_iff _).mpr (copies_detect ((fan_iff _).mp a))

def fan (r n : ℕ) : Criterion (Ordered r n) where
  ok := FanDetection
  retract u h := u.fan (copies_fan h)
  varies a := a.fan

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem copies_single (a : Single μ Q A) (h : Hodge.Weighted.System μ (D → V)) :
    Single μ Q (copies A D) := by
  obtain ⟨s,k⟩ := (compatible_corners a.system).mp a.solve
  refine ⟨h,(compatible_corners h).mpr ⟨fun t => copies_ss (s t) D,fun b => ?_⟩⟩
  choose u l using fun j => k (piece b j)
  refine ⟨fun x j => u j x,fun e => ⟨funext fun j => (l j e).1,funext fun j => (l j e).2.1,?_⟩⟩
  funext j
  rw [Pi.sub_apply,Pi.sub_apply,Hodge.Weighted.proj,Hodge.Weighted.proj]
  exact (l j e).2.2

theorem retract_single (hr : 0 < r) (t : Summand A (copies B D)) (k : ∃ μ, Single μ Q B) :
    ∃ μ, Single μ Q A := by
  obtain ⟨μ,a⟩ := k
  obtain ⟨e⟩ := padic_iso 2
  obtain ⟨ν,w⟩ := Growth.Coordinates.all_ranks hr e id
  have c := Single.correct hr (w.system hr W) a.conditions.1 a.conditions.2
  have d := copies_single c (Correction.system (w.system hr (D → W)) μ)
  exact ⟨_,d.project t (Correction.system (w.system hr V) μ)⟩

def chamber {r n : ℕ} (hr : 0 < r) (Q : Packets n) : Criterion (Ordered r n) where
  ok A := ∃ μ, Single μ Q A
  retract := fun t h => retract_single hr t h
  varies a := a.chamber Q hr

end CatLib.Frobenius.Deformation
