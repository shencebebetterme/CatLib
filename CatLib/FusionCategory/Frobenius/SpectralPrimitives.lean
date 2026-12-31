/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:55:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrescribedPrimitives

/-! # A simultaneous natural choice fixing the prescribed primitives -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Module Set
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 185000


namespace Coordinates
open Sphere Hodge.Weighted groupCohomology
open Spectrum (circle)
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {P : Set ℂ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {α : FreePair → FreePair} {σ : Representation ℂ (Ordered r 4) V}

namespace Test
variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem accepts_iff {t : Test r V} {v w : V} (h : t.Accepts κ α v) :
    t.Accepts κ α w ↔
      w - v ∈ LinearMap.ker (t.rep (Four.zero r) - 1) ⊓
        ((support (shift t.b v)).toSubmodule ⊓
          if t.Prescribed κ α then ⊥ else ⊤) := by
  have s : w-v ∈ LinearMap.ker (t.rep (Four.zero r) - 1) ↔
      diff t.rep w (Four.zero r) = t.b (Four.zero r) := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,map_sub,End.one_apply,← h.start,diff,diff]
    rw [show t.rep (Four.zero r) w - t.rep (Four.zero r) v - (w-v) =
      (t.rep (Four.zero r) w - w) - (t.rep (Four.zero r) v - v) by abel,sub_eq_zero]
  have e : w-v ∈ (if t.Prescribed κ α then ⊥ else ⊤ : Submodule ℂ V) ↔
      (t.Prescribed κ α → w = 0) := by
    by_cases a : t.Prescribed κ α
    · simp [a,h.extra a]
    simp [a]
  rw [Submodule.mem_inf,Submodule.mem_inf,s,e]
  exact ⟨fun u => ⟨u.start,(h.core.translate w).mp u.core,u.extra⟩,
    fun u => ⟨u.1,(h.core.translate w).mpr u.2.1,u.2.2⟩⟩

variable (κ α r V)

theorem choose_all (hr : 0 < r) :
    ∃ μ : Weights (Ordered r 4), ∀ t : Test r V, t.Accepts κ α (lift μ t.b.val) := by
  have one_case (t : Test r V) : ∃ v : V, t.Accepts κ α v := by
    obtain ⟨μ,h⟩ := finite_list κ α hr (fun _ : Unit => t)
    exact ⟨_,h ()⟩
  choose v h using one_case
  let U (t : Test r V) : Submodule ℂ V :=
    LinearMap.ker (t.rep (Four.zero r) - 1) ⊓
      ((support (shift t.b (v t))).toSubmodule ⊓
        if t.Prescribed κ α then ⊥ else ⊤)
  have a (s : Finset (Test r V)) :
      ∃ μ : Weights (Ordered r 4), ∀ t ∈ s, lift μ t.b.val - v t ∈ U t := by
    obtain ⟨μ,m⟩ := finite_list κ α hr (fun i : s => i.val)
    exact ⟨μ,fun t ht => (accepts_iff (h t)).mp (m ⟨t,ht⟩)⟩
  obtain ⟨μ,m⟩ := simultaneous_mod (G := Ordered r 4) (V := V) (fun t : Test r V => t.b.val) v U a
  exact ⟨μ,fun t => (accepts_iff (h t)).mpr (m t)⟩

end Test

variable [FiniteDimensional ℂ V] {μ : Weights (Ordered r 4)}

theorem normalizes (hr : 0 < r)
    (a : ∀ t : Test r V, t.Accepts κ α (lift μ t.b.val))
    (s : σ.IsSemisimpleRepresentation) (z : V) :
    Normalized μ σ z := by
  let b := coboundary σ z
  have core : Core b (lift μ (diff σ z)) := (a ⟨σ,s,b⟩).core
  have solve : diff σ (lift μ (diff σ z)) = diff σ z := by
    obtain ⟨S⟩ := Hodge.fourForms_nonempty hr V
    obtain ⟨v,m⟩ := Hodge.Weighted.select S s b false
    have e : diff σ v = diff σ z :=
      m.exact_loop ((H1π_eq_zero_iff _).mpr ⟨z,rfl⟩)
    have q := Core.keep (core v m.mem) LinearMap.id (fun g => by rw [e]; rfl)
    rw [show lift μ (diff σ z) = v from q,e]
  refine ⟨solve,?_⟩
  let τ : Representation ℂ (Ordered r 4) V := σ.comp (Four.turnPair r)
  have ss : τ.IsSemisimpleRepresentation := Four.ss_reverse (fun _ : Unit => σ) () s
  let c := coboundary τ z
  have k : Core c (lift μ (diff τ z)) := (a ⟨τ,ss,c⟩).core
  have j : lift μ (diff σ z) ∈ support c := by
    refine (show (support b).toSubmodule ≤ (support c).toSubmodule from ?_) core.mem
    change Submodule.span ℂ _ ≤ (support c).toSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := Four.turnPair_surjective r g
    exact mem_support c x
  exact Core.keep (k _ j) LinearMap.id (fun g =>
    congrArg LinearMap.id (congrFun solve (Four.turnPair r g)).symm)

theorem universal (r : ℕ) (hr : 0 < r) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (κ : ℂ ≃+* PadicAlgCl ℓ) (α : FreePair → FreePair) :
    ∃ μ : Weights (Ordered r 4), System μ V ∧
      ∀ t : Test r V, t.Prescribed κ α → lift μ t.b.val = 0 := by
  obtain ⟨μ,a⟩ := Test.choose_all r κ V α hr
  exact ⟨μ,⟨fun σ s b => (a ⟨σ,s,b⟩).start,fun _ => normalizes hr a⟩,fun t => (a t).extra⟩

end Coordinates

end CatLib.Frobenius.Growth
