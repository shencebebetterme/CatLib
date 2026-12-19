/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:31:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketErrorTests

/-! # Matching the exchanged displacement to all the fan parameters -/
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

def matchedAt (p q i : S) : Submodule ℂ B where
  carrier := {u | ∃ v ∈ parameters B i, ∃ t : B,
    (∀ j ∈ active p q, j ≠ i → (B.ρ (packetStep n r p q j) - 1) t = u) ∧
    (B.ρ (packetStep n r p q i) - 1) (t+v) = u}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,fun _ _ _ => map_zero _,by simp⟩
  add_mem' := by
    rintro u z ⟨v,hv,t,h,e⟩ ⟨w,hw,s,g,d⟩
    refine ⟨v+w,Submodule.add_mem _ hv hw,t+s,fun j hj ji => ?_,?_⟩
    · rw [map_add,h j hj ji,g j hj ji]
    rw [add_add_add_comm,map_add,e,d]
  smul_mem' := by
    rintro a u ⟨v,hv,t,h,e⟩
    refine ⟨a • v,Submodule.smul_mem _ _ hv,a • t,fun j hj ji => ?_,?_⟩
    · rw [map_smul,h j hj ji]
    rw [← smul_add,map_smul,e]

def matchedValues (l p q c : S) : Submodule ℂ B :=
  sharedValues B l p q c ⊓ ⨅ i ∈ active p q, matchedAt B p q i

def matchedQuotient (l p q c : S) := (matchedValues B l p q c).map (allValues B p q).mkQ

theorem matched_le : matchedQuotient B l p q c ≤ sharedQuotient B l p q c :=
  Submodule.map_mono inf_le_left

theorem global_matched (i : S) (hi : i ∈ active p q) : allValues B p q ≤ matchedAt B p q i := by
  rintro u ⟨t,ht⟩
  exact ⟨0,Submodule.zero_mem _,t,fun j hj _ => ht j hj,by rw [add_zero]; exact ht i hi⟩

variable {B} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
include w in
theorem matching_error {u y : B}
    (eq : ∀ j ∈ active p q, B.ρ (D j) y - y = u + b (D j))
    (i : S) (hi : i ∈ active p q) : u ∈ matchedAt B p q i := by
  obtain ⟨z,hz⟩ := incident_primitive w i
  refine ⟨x i-z,parameter_mem w hz,y-x i,fun j hj ji => ?_,?_⟩
  · simp only [active,Finset.mem_erase] at hi
    rw [LinearMap.sub_apply,End.one_apply,map_sub,sub_sub_sub_comm,eq j hj,
      solve_step w hi.2.1 hi.1 ji,add_sub_cancel_right]
  have h : B.ρ (D i) z - z = b (D i) := hz (incident_motion p q)
  rw [sub_add_sub_cancel,LinearMap.sub_apply,End.one_apply,map_sub,sub_sub_sub_comm,
    eq i hi,h,add_sub_cancel_right]

include w in
theorem with_matched [FiniteDimensional ℂ B] (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) :
    ∃ u ∈ matchedValues B l p q c, Separates B p q u := by
  obtain ⟨u,mem,y,eq⟩ := with_shared w pq qc first last
  let : (N).Normal := packet_normal w.ok pq w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  refine ⟨u,?_,separate_projection w pq (canLift_of_semisimple (part B N) ss) eq⟩
  simp only [matchedValues,Submodule.mem_inf,Submodule.mem_iInf]
  exact ⟨mem,matching_error w eq⟩


end CatLib.Frobenius.External.Chord.PacketTest
