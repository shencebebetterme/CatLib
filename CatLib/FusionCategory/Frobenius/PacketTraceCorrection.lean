/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:10:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketInvariantTrace
public import CatLib.FusionCategory.Frobenius.PacketSharedPatching

/-! # Trace-one corrections commuting with a chosen family of tail twists -/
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

def tailFamily (q : S) (s : Finset (orderedMoving (n := n) r 1 S)) : Prop :=
  (∀ g ∈ s, ∃ a d : S, q < a ∧ a < d ∧ g = (bothEnds n r a d)⁻¹) ∧
  ∀ g ∈ s, ∀ h ∈ s, Commute g h

def fixedMaps (p q : S) (s : Finset G) : Submodule ℂ (End ℂ B) :=
  commutant B p q ⊓ ⨅ g ∈ s, LinearMap.ker (B.ρ.linHom B.ρ g - 1)

def traceOnMaps (p q : S) : commutant B p q →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ B).comp (commutant B p q).subtype

theorem trace_on_action (norm : (N).Normal) (g : G) (f : F) :
    traceOnMaps B p q (packetAction B p q norm g f) = traceOnMaps B p q f := by
  change LinearMap.trace ℂ B (B.ρ g * (f.val * B.ρ g⁻¹)) = LinearMap.trace ℂ B f.val
  rw [LinearMap.trace_mul_comm,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (first : ∀ i : S, p ≤ i)
    {s : Finset (orderedMoving (n := n) r 1 S)} (fam : tailFamily q s) {u : B} (hu : u ∈ sharedValues B l p q c)

include ok pq first fam hu in
omit [FiniteDimensional ℂ B] in
theorem preserve_correction (norm : (N).Normal) (g : G) (hg : g ∈ s) (f : F)
    (hit : f.val u ∈ C) : (packetAction B p q norm g f).val u ∈ C := by
  obtain ⟨a,d,qa,ad,rfl⟩ := fam.1 g hg
  obtain ⟨_,fr⟩ := hu.1.2
  change B.ρ (T a d)⁻¹ (f.val (B.ρ ((T a d)⁻¹)⁻¹ u)) ∈ C
  rw [inv_inv,fr.tail a d qa ad]
  have aux := global_tail ok pq first Set.univ hit
  rw [tailValues,Submodule.mem_inf] at aux
  have h := aux.2
  simp only [Submodule.mem_iInf,Submodule.mem_comap] at h
  have diff : B.ρ (T a d)⁻¹ (f.val u) - f.val u ∈ C := h a d qa ad (Set.mem_univ _)
  simpa using (C).add_mem diff hit

include ok hr irr pq first fam hu in
theorem trace_correction (f : F) (ne : f ≠ 0) (hit : f.val u ∈ C) :
    ∃ h ∈ fixedMaps B p q s, LinearMap.trace ℂ B h = 1 ∧ h u ∈ C := by
  have norm := packet_normal ok pq hr
  let U := (C).comap ((LinearMap.applyₗ (R := ℂ) u).comp (F).subtype)
  let L := packetAction B p q norm
  have per (g : G) (hg : g ∈ s) : L g ^ r = 1 := by
    obtain ⟨a,d,_,_,rfl⟩ := fam.1 g hg
    rw [← map_pow,inv_pow,both_period ok,inv_one,map_one]
  have nonzero : ∃ z ∈ U, traceOnMaps B p q z ≠ 0 := by
    obtain ⟨t,nt⟩ := packet_pair_perfect B irr norm f ne
    let z : F := ⟨t.val.comp f.val,fun i v => by
      simp only [LinearMap.comp_apply,f.property i,t.property i]⟩
    refine ⟨z,?_,?_⟩
    · change t.val (f.val u) ∈ C
      exact push_global t hit
    change LinearMap.trace ℂ B (t.val * f.val) ≠ 0
    rw [LinearMap.trace_mul_comm]
    exact nt
  obtain ⟨z,hz,one,fix⟩ := invariant_trace U (traceOnMaps B p q) L s hr per
    (fun g hg v hv => preserve_correction ok pq first fam hu norm g hg v hv)
    (fun g _ => trace_on_action B norm g) (fun g hg h hh => (fam.2 g hg h hh).map L) nonzero
  refine ⟨z.val,?_,one,hz⟩
  rw [fixedMaps,Submodule.mem_inf]
  refine ⟨z.property,?_⟩
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply,sub_eq_zero]
  exact fun g hg => congrArg Subtype.val (fix g hg)

end CatLib.Frobenius.External.Chord.PacketTest
