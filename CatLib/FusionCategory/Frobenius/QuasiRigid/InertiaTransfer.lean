/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:51:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalMonodromy

/-! # A rank criterion for the preservation of unipotence

Inertia acts through commuting unipotents on an open subgroup. One finite quotient then detects unipotence for every element of inertia. Agreement of twisted ranks on that quotient also transfers triviality for wild elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

open Module LinearMap
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace Inertia

variable {I N : Subgroup G} {ρ τ : Representation ℂ G V}

open Filter Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [FiniteDimensional ℂ V] {l : ℕ} [Fact l.Prime] {κ : ℂ ≃+* PadicAlgCl l}
variable [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {p q : ℕ}


/-- Agreement of ranks on all permutation twists, measured at one inertia group. -/
def SameRanks (I : Subgroup G) (ρ τ : Representation ℂ G V) : Prop :=
  ∀ (F : Type) [Group F] [Finite F] (f : G →* F), IsOpen (f.ker : Set G) →
    ∀ (X : Type) [Finite X] [MulAction F X],
      finrank ℂ (permutationTwist.fixed f ρ I X) =
      finrank ℂ (permutationTwist.fixed f τ I X)

variable {m : ℕ} [Fact m.Prime] {ι : ℂ ≃+* PadicAlgCl m}

theorem Relations.transport (r : Relations p I) (hl : l.Coprime p) (hm : m.Coprime p)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (e : SameRanks I ρ τ) (g : G) (hg : g ∈ I) (h : IsNilpotent (ρ g - 1)) :
    IsNilpotent (τ g - 1) := by
  obtain ⟨L,a⟩ := r.monodromy hl c
  obtain ⟨H,b⟩ := r.monodromy hm d
  obtain ⟨N,n⟩ := a.separate r.closed c
  let U := N ⊓ H
  let f := QuotientGroup.mk' U.toSubgroup
  have k : f.ker = U.toSubgroup := QuotientGroup.ker_mk' _
  have o : IsOpen (f.ker : Set G) := k.symm ▸ U.isOpen
  refine transfer (f := f) (QuotientGroup.mk'_surjective _) ?_
    (b.mono (k.le.trans inf_le_right)) (e _ f o) _ hg h
  intro x hx y eq
  exact n _ hx _ ((show x⁻¹ * y ∈ U.toSubgroup from QuotientGroup.eq.mp eq).1)

theorem primary_trivial (hl : l.Coprime p) (c : PlaceContinuous κ.toRingHom ρ) {g : G}
    (h : Primary p g) (u : IsNilpotent (ρ g - 1)) (hp : 0 < p) : ρ g = 1 := by
  obtain ⟨L,a⟩ := small_primary c hl
  obtain ⟨j,b⟩ := (primary_iff g).mp h L
  have z : Primary p (g ^ (p ^ j)) := by
    simpa only [Primary,← pow_mul,mul_comm (p^j),one_pow] using h.pow (p^j)
  have t := a _ b z
  apply LinearMap.ext
  intro x
  exact fixed u (pow_pos hp j) (by rw [← map_pow,t,End.one_apply])

theorem Relations.transport_primary (r : Relations p I) (hp : 0 < p)
    (hl : l.Coprime p) (hm : m.Coprime p)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (e : SameRanks I ρ τ) (g : G) (hg : g ∈ I) (a : Primary p g) (h : ρ g = 1) : τ g = 1 := by
  apply primary_trivial hm d a _ hp
  exact r.transport hl hm c d e g hg (by rw [h,sub_self]; exact ⟨1,pow_one _⟩)

end Inertia

end CatLib.Frobenius.External.Companion
