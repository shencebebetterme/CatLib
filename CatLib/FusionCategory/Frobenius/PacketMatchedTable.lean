/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:32:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMatched

public import CatLib.FusionCategory.Frobenius.PacketFanTable

/-! # Sampling only classes compatible with the incident twists at every mark -/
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

def HasMatched : Prop :=
  ∀ l p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) → (∀ i : S, i ≤ l) →
    ∃ u ∈ matchedValues B l p q c, Separates B p q u

theorem HasMatched.shared (h : HasMatched B) : HasShared B := by
  intro a i j k ij jk start finish
  obtain ⟨u,mem,sep⟩ := h a i j k ij jk start finish
  exact ⟨u,mem.1,sep⟩

def MatchedCollapse (l p q c : S) : Prop :=
  ∀ u ∈ matchedValues B l p q c, ∃ f : commutant B p q, f ≠ 0 ∧ f.val u ∈ allValues B p q

variable [FiniteDimensional ℂ B]

theorem has_matched {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x) : HasMatched B :=
  fun _ _ _ _ => with_matched w

theorem matched_rank_le : finrank ℂ (matchedQuotient B l p q c) ≤
    finrank ℂ (sharedQuotient B l p q c) := Submodule.finrank_mono (matched_le B)

def MatchedTable (l p q c : S) : Prop :=
  ∃ v : Fin (finrank ℂ (matchedQuotient B l p q c)) → sharedValues B l p q c,
    (∀ i, (v i).val ∈ matchedValues B l p q c) ∧
    (∀ i, (allValues B p q).mkQ (v i).val =
      ((finBasis ℂ (matchedQuotient B l p q c)) i).val) ∧
    traceGrid B l p q c (fanTwists n r c) v

theorem matched_table_iff (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c) (first : ∀ i : S, p ≤ i) :
    MatchedTable B l p q c ↔ MatchedCollapse B l p q c := by
  let e := finBasis ℂ (matchedQuotient B l p q c)
  constructor
  · rintro ⟨v,_,lift,table⟩ u mem
    exact grid_correction e v lift table ⟨u,mem,rfl⟩
  intro h
  choose v hv eq using fun i => (show ∃ u ∈ matchedValues B l p q c,
    (allValues B p q).mkQ u = (e i).val from (e i).property)
  refine ⟨fun i => ⟨v i,(hv i).1⟩,hv,eq,fun t => ?_⟩
  have m : (∑ i, ((t i).val : ℂ) • v i) ∈ matchedValues B l p q c :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
  obtain ⟨f,ne,hit⟩ := h _ m
  exact trace_correction ok hr irr pq first (fan_family ok qc) m.1 f ne hit

theorem matched_of_fan (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c) (first : ∀ i : S, p ≤ i)
    (h : FanTable B l p q c) : MatchedTable B l p q c := by
  apply (matched_table_iff B ok hr irr pq qc first).mpr
  exact fun u mem => (fan_table_iff B ok hr irr pq qc first).mp h u mem.1

theorem detect_matched (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) (table : MatchedTable B l p q c) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  obtain ⟨u,mem,sep⟩ := with_matched w pq qc first last
  obtain ⟨f,ne,hit⟩ := (matched_table_iff B ok hr irr pq qc first).mp table u mem
  exact ne (sep f hit)


end CatLib.Frobenius.External.Chord.PacketTest
