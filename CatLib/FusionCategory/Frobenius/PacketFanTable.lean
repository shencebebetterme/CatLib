/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:12:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTraceGrid

/-! # Sampling using the common centralizer of the packet and one fan -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



def fanTwists (n r : ℕ) (c : S) :=
  (Finset.univ.filter fun d : S => c < d).image fun d => (bothEnds n r c d)⁻¹

theorem fan_family (ok : S ⊆ Finset.Icc 1 n) (qc : Gap q c) :
    tailFamily q (fanTwists n r c) := by
  constructor
  · intro g hg
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨c,d,qc.lt,(Finset.mem_filter.mp hd).2,rfl⟩
  intro g hg h hh
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hh
  exact (touching ok c d e).inv_left.inv_right

variable [FiniteDimensional ℂ B]

/-- Choose lifts of a basis once. Each sample asks for the consistency
of an inhomogeneous linear system with a prescribed trace. -/
def FanTable (l p q c : S) : Prop :=
  ∃ v : Fin (finrank ℂ (sharedQuotient B l p q c)) → sharedValues B l p q c,
    (∀ i, (allValues B p q).mkQ (v i).val =
      ((finBasis ℂ (sharedQuotient B l p q c)) i).val) ∧
    traceGrid B l p q c (fanTwists n r c) v

theorem fan_table_iff (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c) (first : ∀ i : S, p ≤ i) :
    FanTable B l p q c ↔ SharedCollapse B l p q c := by
  let e := finBasis ℂ (sharedQuotient B l p q c)
  constructor
  · rintro ⟨v,h,table⟩
    exact collapse_of_trace_grid e v h table
  intro collapse
  obtain ⟨v,h⟩ := shared_lifts B e
  exact ⟨v,h,(trace_grid_iff e v h ok hr irr pq first (fan_family ok qc)).mp collapse⟩

theorem detect_fan_table (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) (table : FanTable B l p q c) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B :=
  detect_patching B ok size hr irr pq qc first last ((fan_table_iff B ok hr irr pq qc first).mp table)

end CatLib.Frobenius.External.Chord.PacketTest
