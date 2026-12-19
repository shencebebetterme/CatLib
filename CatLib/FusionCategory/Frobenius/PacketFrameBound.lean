/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFrame

/-! # Dimension estimates using compatible primitives at every cut -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q


open Defect

/-- Span of the projected solutions together with global solutions. -/
def frameSpan (p q : S) (L : Submodule ℂ (commutant B p q)) : Submodule ℂ B :=
  allValues B p q ⊔ ⨆ f : L, (frames B p q).map f.val.val

def EnoughFrames : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) →
    ∀ L : Submodule ℂ (commutant B p q),
    finrank ℂ L + finrank ℂ (allValues B p q) ≤ finrank ℂ (frameSpan B p q L)

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include ok size hr irr pq qc first

theorem frame_bound (L : Submodule ℂ (commutant B p q)) :
    finrank ℂ (invisible B) * finrank ℂ L + finrank ℂ (allValues B p q) ≤
      finrank ℂ (frameSpan B p q L) := by
  apply projected_space B ok size hr irr pq qc first L _ le_sup_left
  intro s f t
  have lift : ∃ u ∈ frames B p q, (u,t.val.2) ∈ compatible s p q := by
    by_cases e : t.val.2 = 0
    · rw [e]
      exact ⟨0,Submodule.zero_mem _,(compatible s p q).zero_mem⟩
    obtain ⟨x,w⟩ := witness s ok size hr irr e
    exact with_frame w pq qc first
  obtain ⟨u,mem,y,hy⟩ := lift
  obtain ⟨v,hv⟩ := t.property
  have delta : t.val.1-u ∈ allValues B p q := by
    refine ⟨v-y,fun i hi => ?_⟩
    rw [map_sub,sub_sub_sub_comm,hv i hi,hy i hi,add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.mpr ⟨_,push_global f.val delta,f.val.val u,?_,?_⟩
  · exact (le_iSup (fun g : L => (frames B p q).map g.val.val) f)
      (show f.val.val u ∈ (frames B p q).map f.val.val from ⟨u,mem,rfl⟩)
  rw [map_sub,sub_add_cancel]

omit pq qc first in
theorem enough_frames (ne : invisible B ≠ ⊥) : EnoughFrames B := by
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr ne
  intro i j k ij jk start L
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
    (frame_bound B ok size hr irr ij jk start L)

end CatLib.Frobenius.External.Chord.PacketTest
