/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:09:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossingFixed
public import CatLib.FusionCategory.Frobenius.PacketFrame

/-! # Simultaneous constraints on the same exchanged displacement -/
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

/-- The same right hand side must work in every row after the two corrections
obtained by averaging at the mark a. -/
def fanValues (p q a : S) : Submodule ℂ B where
  carrier := {u | ∃ v ∈ sectors B a p q, ∃ t : B, ∀ i ∈ active p q,
    (B.ρ (packetStep n r p q i) - 1) (t - side a p q i v) = u}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,fun i _ => by simp⟩
  add_mem' := by
    rintro u u' ⟨v,hv,t,ht⟩ ⟨v',hv',t',ht'⟩
    exact ⟨v+v',Submodule.add_mem _ hv hv',t+t',fun i hi => by
      rw [map_add (side a p q i),add_sub_add_comm,map_add,ht i hi,ht' i hi]⟩
  smul_mem' := by
    rintro d u ⟨v,hv,t,ht⟩
    exact ⟨d • v,Submodule.smul_mem _ _ hv,d • t,fun i hi => by
      rw [map_smul (side a p q i),← smul_sub,map_smul,ht i hi]⟩

def sharedValues (l p q c : S) : Submodule ℂ B :=
  crossingValues B l p q c ⊓ frames B p q ⊓ ⨅ a ∈ active p q, fanValues B p q a

variable {B} {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w pq in
theorem fan_value {y u : B} (eq : ∀ i ∈ active p q, B.ρ (D i) y - y = u + b (D i))
    {a : S} (ha : a ∈ active p q) : u ∈ fanValues B p q a := by
  obtain ⟨z,v,hv,h⟩ := split_solution w (.inl pq) ha
  refine ⟨v,hv,y-z,fun i hi => ?_⟩
  let t := z + side a p q i v
  have fix : B.ρ (D i) t - t = b (D i) := by
    have e : B.ρ (D i) t - b (D i) = t := h i
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))
  rw [sub_sub,LinearMap.sub_apply,End.one_apply]
  change B.ρ _ (y-t) - (y-t) = _
  rw [map_sub,sub_sub_sub_comm,eq i hi,fix,add_sub_cancel_right]

variable [FiniteDimensional ℂ B]

include w pq qc first last in
theorem with_shared :
    ∃ u ∈ sharedValues B l p q c, ∃ y : B, ∀ i ∈ active p q,
      B.ρ (D i) y - y = u + b (D i) := by
  obtain ⟨y,z,cross,step,tail⟩ := crossing_pair w pq qc first last
  obtain ⟨mem,eq⟩ := frame_of_pair w step tail
  refine ⟨z-y,?_,y,eq⟩
  rw [sharedValues,Submodule.mem_inf]
  refine ⟨⟨cross,mem⟩,?_⟩
  simp only [Submodule.mem_iInf]
  exact fun _ ha => fan_value w pq eq ha

end CatLib.Frobenius.External.Chord.PacketTest
