/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:12:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTraceCorrection

/-! # A smaller finite grid for packet patching with normalized corrections -/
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



local notation "F" => commutant B p q
local notation "G" => orderedMoving (n := n) r 1 S

local notation "C" => allValues B p q

def traceGrid (l p q c : S) (s : Finset G) {ι : Type} [Fintype ι]
    (v : ι → sharedValues B l p q c) : Prop :=
  ∀ t : ι → Fin (finrank ℂ (fixedMaps B p q s) + 1),
    ∃ f ∈ fixedMaps B p q s, LinearMap.trace ℂ B f = 1 ∧
      f (∑ i, ((t i).val : ℂ) • (v i).val) ∈ allValues B p q

theorem fixedMaps_le (p q : S) (s : Finset G) : fixedMaps B p q s ≤ commutant B p q :=
  inf_le_left

variable {B} [FiniteDimensional ℂ B] {s : Finset (orderedMoving (n := n) r 1 S)}
    {ι : Type} [Fintype ι] (e : Basis ι ℂ (sharedQuotient B l p q c))
    (v : ι → sharedValues B l p q c)
    (lift : ∀ i, (allValues B p q).mkQ (v i).val = (e i).val)

theorem fixedMaps_rank (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (p q : S) (s : Finset G) :
    finrank ℂ (fixedMaps B p q s) ≤ finrank ℂ (commutant B p q) :=
  Submodule.finrank_mono (fixedMaps_le B p q s)

/-- Interpolation only needs a spanning family for the subspace on which
a correction is sought. The sampled values may belong to a smaller subspace. -/
theorem grid_correction {Z : Submodule ℂ (B ⧸ C)}
    (d : Basis ι ℂ Z) (v : ι → sharedValues B l p q c)
    (hv : ∀ i, (C).mkQ (v i).val = (d i).val)
    (table : traceGrid B l p q c s v) {u : B} (hu : (C).mkQ u ∈ Z) :
    ∃ f : commutant B p q, f ≠ 0 ∧ f.val u ∈ C := by
  by_contra! fail
  let W := sharedValues B l p q c
  let L := fixedMaps B p q s
  let a : Z := ⟨(C).mkQ u,hu⟩
  let y := ∑ i, d.repr a i • v i
  have diff : u - y.val ∈ C := by
    have eq : (C).mkQ y.val = (C).mkQ u := by
      simp only [y,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,hv]
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (d.sum_repr a)
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,eq,sub_self]
  have good : Function.Injective (evalQuotient W C L (0+y)) := by
    rw [zero_add,evalQuotient_iff]
    intro f h
    let g : F := ⟨f.val,f.property.1⟩
    have z : g = 0 := by
      by_contra ne
      apply fail g ne
      have b := push_global g diff
      rw [map_sub] at b
      simpa only [g,sub_add_cancel] using (C).add_mem b (show g.val y.val ∈ C from h)
    exact Subtype.ext (congrArg (fun h : F => h.val) z)
  obtain ⟨t,ht⟩ := sample (evalQuotient W C L) v Finset.univ (fun i => d.repr a i) 0 good
  rw [zero_add,evalQuotient_iff] at ht
  obtain ⟨f,hf,one,hit⟩ := table t
  have vanish : f = 0 := congrArg Subtype.val (ht ⟨f,hf⟩ (by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using hit))
  exact zero_ne_one ((map_zero (LinearMap.trace ℂ B)).symm.trans (vanish ▸ one))

include e lift in
theorem collapse_of_trace_grid (table : traceGrid B l p q c s v) :
    SharedCollapse B l p q c := by
  intro u mem
  exact grid_correction e v lift table ⟨u,mem,rfl⟩

include e lift in
theorem trace_grid_iff (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (first : ∀ i : S, p ≤ i) (fam : tailFamily q s) :
    SharedCollapse B l p q c ↔ traceGrid B l p q c s v := by
  refine ⟨?_,collapse_of_trace_grid e v lift⟩
  intro h t
  have mem : (∑ i, ((t i).val : ℂ) • (v i).val) ∈ sharedValues B l p q c :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v i).property
  obtain ⟨f,ne,hit⟩ := h _ mem
  exact trace_correction ok hr irr pq first fam mem f ne hit

end CatLib.Frobenius.External.Chord.PacketTest
