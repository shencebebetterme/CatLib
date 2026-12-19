/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:39:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCommutator

/-! # Generation by the displacement of one short twist -/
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



/-- A packet generates the whole coefficient space from a subspace. -/
def Fills (i j : S) (A : Submodule ℂ B) : Prop :=
  ∀ U : Submodule ℂ B, A ≤ U →
    (∀ k : S, ∀ v ∈ U, B.ρ (packetStep n r i j k) v ∈ U) → U = ⊤

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x)

omit [FiniteDimensional ℂ B] in
private theorem quotient_zero {U : Submodule ℂ B} {M : S → End ℂ (B ⧸ U)}
    {f : intertwining B p q M} (eq : f.val = U.mkQ) (zero : f = 0) : U = ⊤ := by
  apply top_unique
  intro v _
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ v = 0
  rw [← eq,zero]; rfl

include w in
theorem fills_shared (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) :
    Fills B p q (crossingValues B l p q c) := by
  obtain ⟨y,z,mem,h,_⟩ := crossing_pair w pq qc first last
  intro U le keep
  let M (i : S) := U.mapQ U (B.ρ (D i)) (fun v hv => keep i v hv)
  let f : intertwining B p q M := ⟨U.mkQ,fun _ _ => rfl⟩
  apply quotient_zero (f := f) rfl
  apply cyclic_of_steps w (.inl pq) y f
  intro i
  by_cases off : i = p ∨ i = q
  · rw [inactive w pq i off,sub_self,map_zero]
  rw [h i (not_or.mp off).1 (not_or.mp off).2]
  exact (Submodule.Quotient.mk_eq_zero U).mpr (le mem)

include w in
theorem fills_step (gap : CyclicGap p q) (i : S) (ip : i ≠ p) (iq : i ≠ q)
    (A : Submodule ℂ B) (step : ∀ U : Submodule ℂ B, A ≤ U →
      (∀ k : S, ∀ v ∈ U, B.ρ (D k) v ∈ U) → transform b (D i) (x i) - x i ∈ U) :
    Fills B p q A := by
  intro U le keep
  let M (k : S) := U.mapQ U (B.ρ (D k)) (fun v hv => keep k v hv)
  let f : intertwining B p q M := ⟨U.mkQ,fun _ _ => rfl⟩
  apply quotient_zero (f := f) rfl
  exact cyclic w gap i ip iq f ((Submodule.Quotient.mk_eq_zero U).mpr (step U le keep))

omit [FiniteDimensional ℂ B] in
theorem affine_fixed {i j : S} {v : B}
    (e : delta (homogeneous b) i j (v,1) = 0) : transform b (T i j) v = v := by
  have h := (zero_iff b (T i j) v).mp e
  change B.ρ _ v - b _ = v
  rw [← h,sub_sub_cancel]

include w in
theorem side_action (pq : Gap p q) (v : B) : transform b (T p q) v = v :=
  affine_fixed (by rw [w.edge_zero pq,LinearMap.zero_apply])

include w in
theorem fills_neighbors (pq : Gap p q) (qc : Gap q c) (lp : CyclicGap l p) :
    Fills B q c ((fixed B p q).map (changeMap B p c)) ∧
    Fills B l p ((fixed B p q).map (changeMap B q l)) := by
  obtain ⟨o,h₀,hQ,hP⟩ := w.adjacent_primitive lp (.inl pq) (.inl qc)
  have mem (i : S) (hi : i = p ∨ i = q) : x i - o ∈ fixed B p q := by
    intro a d ap dp aq dq
    rw [← difference b,affine_fixed (w.support a d i (by grind) (by grind)),
      affine_fixed (h₀ a d (by simp [ap,aq]) (by simp [dp,dq]))]
  have move (i j : S) (hi : i = p ∨ i = q) (fix : transform b (T i j) o = o) :
      transform b (T i j) (x i) - x i ∈ (fixed B p q).map (changeMap B i j) := by
    refine ⟨_,mem i hi,?_⟩
    change B.ρ _ (x i-o) - (x i-o) = _
    rw [← difference b,fix,sub_sub_sub_cancel_right]
  constructor
  · apply fills_step w (.inl qc) p pq.lt.ne (pq.lt.trans qc.lt).ne
    intro U le keep
    have t := U.neg_mem (keep p _ (le (move p c (.inl rfl) (affine_fixed hP))))
    rw [← difference b,packetStep,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      side_action w pq,side_action w pq,← Equiv.Perm.mul_apply,inv_mul_cancel,
      Equiv.Perm.one_apply,neg_sub] at t
    rw [packetStep,map_mul,map_inv,Equiv.Perm.mul_apply,side_action w pq]
    exact t
  apply fills_step w lp q (CyclicGap.two w.size lp (.inl pq)).symm pq.lt.ne'
  intro U le _
  have inv : (transform b (T p q))⁻¹ (x q) = x q :=
    (Equiv.symm_apply_eq _).mpr (side_action w pq _).symm
  rw [packetStep,both_swap n r q p,map_mul,map_inv,Equiv.Perm.mul_apply,inv]
  exact le (move q l (.inr rfl) (by rw [both_swap n r q l]; exact affine_fixed hQ))

end CatLib.Frobenius.External.Chord.PacketTest
