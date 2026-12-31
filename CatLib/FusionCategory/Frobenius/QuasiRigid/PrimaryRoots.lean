/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:05:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimaryLift

/-! # Roots of primary elements in a closed subgroup
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {p r : ℕ} {g : G} {I : Subgroup G}

/-- Taking a prime-to-p root of a pro-p element can be done inside any
closed subgroup containing it. This does not require a continuous action
of the subgroup on the eventual target. -/
theorem Primary.root (h : Primary p g) (cop : p.Coprime r) (cl : IsClosed (I : Set G))
    (hi : g ∈ I) : ∃ y ∈ I, y ^ r = g := by
  let S := (fun x : G => x ^ r) '' (I : Set G)
  have closed : IsClosed S := (cl.isCompact.image (continuous_id.pow r)).isClosed
  change g ∈ S
  by_contra ne
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (closed.isOpen_compl.preimage (continuous_const (y := g) |>.mul continuous_id))
    (show g * 1 ∉ S by simpa)
  obtain ⟨k,hk⟩ := (primary_iff g).mp h N
  obtain ⟨a,m,b⟩ := Nat.chineseRemainder (cop.symm.pow_right k) 0 1
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp m
  have eq : (g : G ⧸ N.toSubgroup) = ((g ^ u) ^ r : G) := by
    rw [QuotientGroup.mk_pow,QuotientGroup.mk_pow,← pow_mul,mul_comm,
      pow_eq_pow_of_modEq b (show (g : G ⧸ N.toSubgroup) ^ p ^ k = 1 by
        rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hk),pow_one]
  apply sub ((QuotientGroup.eq (s := N.toSubgroup)).mp eq)
  exact ⟨g ^ u,I.pow_mem hi _,(mul_inv_cancel_left _ _).symm⟩


variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] {s : G →* B}

/-- The lift can be kept in a prescribed closed inertia subgroup. -/
theorem Primary.lift_in (h : Primary p (s g)) (hp : p.Prime) (c : Continuous s)
    (cl : IsClosed (I : Set G)) (hi : g ∈ I) :
    ∃ y ∈ I, Primary p y ∧ s y = s g := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp cl.isCompact
  obtain ⟨x,a,e⟩ := Primary.lift (s := s.comp I.subtype) (g := ⟨g,hi⟩) hp
    (c.comp continuous_subtype_val) h
  exact ⟨x,x.property,a.map I.subtype continuous_subtype_val,e⟩

/-- The prime-to-p part of a finite group order works as a single
ramification bound on every tame subgroup, even with infinitely many
subgroups or an infinite source. -/
theorem Primary.bound (hp : p.Prime) (c : Continuous s) {a : ℕ}
    (size : Nat.card B = p ^ a * r) (cl : IsClosed (I : Set G)) (hi : g ∈ I)
    (kill : ∀ x ∈ I, Primary p x → s x = 1) :
    s (g ^ r) = 1 := by
  have t : Primary p (s (g ^ r)) := by
    apply (primary_iff _).mpr
    intro N
    refine ⟨a,?_⟩
    rw [map_pow,← pow_mul,mul_comm,← size,pow_card_eq_one']
    exact N.one_mem
  obtain ⟨y,m,h,e⟩ := t.lift_in hp c cl (I.pow_mem hi r)
  exact e.symm.trans (kill y m h)

end CatLib.Frobenius.External.Companion
