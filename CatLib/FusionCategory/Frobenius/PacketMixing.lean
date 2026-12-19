/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:42:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketEigenEscape

/-! # Cyclicity for three neighboring packets and repeated eigenvalues -/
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



def ThreePackets (l p q c : S) : Prop :=
  Fills B p q (crossingValues B l p q c) ∧
  Fills B q c ((fixed B p q).map (changeMap B p c)) ∧
  Fills B l p ((fixed B p q).map (changeMap B q l))

def CrossingMixing (l p q c : S) : Prop :=
  finrank ℂ (imageSum B l p q c) = 1 ∧
  Mixes (B.ρ (T p c)) (B.ρ (T q l)) (fixed B p q) (imageSum B l p q c) ∧
  Mixes (B.ρ (T q l)) (B.ρ (T p c)) (fixed B p q) (imageSum B l p q c)

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w pq qc first last in
theorem three_packets : ThreePackets B l p q c := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  exact ⟨fills_shared w pq qc first last,fills_neighbors w pq qc lp⟩

include w six pq qc first last in
theorem crossing_mixing (small : finrank ℂ (fixed B p q) ≤ finrank ℂ (jointFixed B l p q c) + 2) :
    CrossingMixing B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have bound := triple_bound w six pq qc first last
  have dim : finrank ℂ (imageSum B l p q c) ≤ 1 := by omega
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have four : Four l p q c := .inl ⟨lp,.inl pq,.inl qc⟩
  obtain ⟨v,hv,fv,mv⟩ := opposite_move w six four
  obtain ⟨u,hu,fu,mu⟩ := opposite_move w six four.reverse
  have mem : u ∈ fixed B p q := fun i j ip jp iq jq => hu i j iq jq ip jp
  obtain ⟨e₁,e₂⟩ := crossing_escape w pq qc lp
  have le := image_sum_le B w.ok pq qc first last
  have a (z : B) (hz : z ∈ fixed B p q) : B.ρ (T p c) z - z ∈ imageSum B l p q c :=
    Submodule.mem_sup_left ⟨z,hz,rfl⟩
  have d (z : B) (hz : z ∈ fixed B p q) : B.ρ (T q l) z - z ∈ imageSum B l p q c :=
    Submodule.mem_sup_right ⟨z,hz,rfl⟩
  refine ⟨le_antisymm dim (Submodule.one_le_finrank_iff.mpr ?_),?_,?_⟩
  · exact fun h => mv (sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp (h ▸ a v hv)))
  · exact eigen_escape e₂ dim le a le_sup_right ⟨v,hv,mv⟩ ⟨u,fu,mu⟩
      (fun _ _ ki ti => commute_of_separated w.ok (CyclicGap.sep (.inl pq) (.inl qc) ki ti))
      w.ok w.level
  apply eigen_escape e₁ dim le d le_sup_left ⟨u,mem,mu⟩ ⟨v,fv,mv⟩ _ w.ok w.level
  intro k t kp tp
  rw [both_swap n r q l]
  exact commute_of_separated w.ok (CyclicGap.sep lp (.inl pq) kp tp)

include six pq qc first last in
theorem detect_simple_spectrum (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible)
    (small : finrank ℂ (fixed B p q) ≤ finrank ℂ (jointFixed B l p q c) + 2)
    (thin : (∀ a : ℂ, a ≠ 1 → finrank ℂ (End.eigenspace (B.ρ (T p c)) a) ≤ 1) ∨
      (∀ a : ℂ, a ≠ 1 → finrank ℂ (End.eigenspace (B.ρ (T q l)) a) ≤ 1)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose y hy using omitted B b ok (by omega) loc
  have u : WindowWitness B b y := ⟨hr,ok,by omega,irr,loc,fail,hy⟩
  obtain ⟨dim,m₁,m₂⟩ := crossing_mixing u six pq qc first last small
  have le := image_sum_le B ok pq qc first last
  rcases thin with t|t
  · obtain ⟨a,ha,h⟩ := m₁.repeated le dim
    exact (t a ha).not_gt h
  obtain ⟨a,ha,h⟩ := m₂.repeated le dim
  exact (t a ha).not_gt h

end CatLib.Frobenius.External.Chord.PacketTest
