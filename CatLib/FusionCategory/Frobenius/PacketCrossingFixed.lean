/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:08:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSectorSingle
public import CatLib.FusionCategory.Frobenius.OmissionPair

/-! # A product of crossing twists fixing the difference of two primitives -/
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

/-- The tail fixes the vector and the two crossing twists take it around a two-step loop. -/
def productFixed (l p q c : S) :=
  fixed B p q ⊓ LinearMap.ker (B.ρ (T l q * T p c) - 1)

def crossingValues (l p q c : S) :=
  (productFixed B l p q c).map (changeMap B p c)

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w pq first last in
private theorem closing_trivial (v : B) : transform b (T l p) v = v := by
  have detect : DetectsPackets (send b) :=
    detects_packets B w.level w.ok w.size w.irr b w.localize w.fail
  have t : send b (T l p) = 1 := by
    apply detect pq
    intro k
    have comm (a : S) : Commute (T l p) (T k a) := by
      apply commute_of_separated w.ok
      have := first k
      have := last k
      have := first a
      have := last a
      unfold Separated
      grind
    exact ((comm p).mul_right (comm q).inv_right).map _
  have eq : homogeneous b (T l p) = homogeneous b 1 :=
    (same b).mpr (t.trans (map_one _).symm)
  have z := (zero_iff b (T l p) v).mp (by rw [eq,map_one,sub_self,LinearMap.zero_apply])
  change B.ρ _ v - b _ = v
  rw [← z,sub_sub_cancel]

include w pq qc first last in
/-- The exchanged point and its common image are interchanged by the two
endpoint motions. The point on the original cut gives a shared origin. -/
theorem crossing_pair :
    ∃ y z : B, z-y ∈ crossingValues B l p q c ∧
      (∀ i : S, i ≠ p → i ≠ q → transform b (D i) y = z) ∧
      ∀ a d : S, q < a → a < d → transform b (T a d) y = y ∧ transform b (T a d) z = z := by
  have ql := qc.lt.trans_le (last c)
  have pl := pq.lt.trans ql
  have lp : CyclicGap l p := .inr ⟨pl,fun i => ⟨first i,last i⟩⟩
  obtain ⟨o,h₀,hQ,hP⟩ := w.adjacent_primitive lp (.inl pq) (.inl qc)
  have fix (a d : S) (e : delta (homogeneous b) a d (o,1) = 0) :
      transform b (T a d) o = o := by
    have eq : B.ρ (T a d) o - o = b (T a d) := (zero_iff b _ _).mp e
    change B.ρ _ o - b _ = o
    rw [← eq,sub_sub_cancel]
  obtain ⟨y,z,h,tail⟩ := common_pair w pq qc first
  have yz : transform b (T p c) y = z := by
    have e := h c (pq.lt.trans qc.lt).ne' qc.lt.ne'
    have side : transform b (T q c) y = y := by
      have k := (zero_iff b (T q c) y).mp (by
        change delta (homogeneous b) q c (y,1) = 0
        rw [w.edge_zero qc,LinearMap.zero_apply])
      change B.ρ _ y - b _ = y
      rw [← k,sub_sub_cancel]
    have inv : (transform b (T q c))⁻¹ y = y := (Equiv.symm_apply_eq _).mpr side.symm
    rwa [packetStep,both_swap n r c p,both_swap n r c q,map_mul,map_inv,
      Equiv.Perm.mul_apply,inv] at e
  have zy : transform b (T l q) z = y := by
    have e := h l pl.ne' ql.ne'
    rw [packetStep,map_mul,map_inv,Equiv.Perm.mul_apply,closing_trivial w pq first last] at e
    exact ((Equiv.symm_apply_eq _).mp e).symm
  have mem : y-o ∈ fixed B p q := by
    intro a d ap dp aq dq
    have after (i : S) (ip : i ≠ p) (iq : i ≠ q) : q < i :=
      lt_of_le_of_ne ((pq.out i).resolve_left (not_le.mpr (lt_of_le_of_ne (first i) ip.symm))) iq.symm
    have f : transform b (T a d) y = y := by
      rcases lt_trichotomy a d with e|e|e
      · exact (tail a d (after a ap aq) e).1
      · rw [e,both_self,map_one]; rfl
      rw [both_swap n r a d]
      exact (tail d a (after d dp dq) e).1
    rw [← difference b,f,fix a d (h₀ a d (by simp [ap,aq]) (by simp [dp,dq]))]
  refine ⟨y,z,⟨y-o,⟨mem,?_⟩,?_⟩,h,tail⟩
  · change B.ρ _ (y-o) - (y-o) = 0
    rw [← difference b,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,yz,zy,
      fix p c hP,fix l q hQ,sub_self]
  change B.ρ _ (y-o) - (y-o) = z-y
  rw [← difference b,yz,fix p c hP]
  abel

end CatLib.Frobenius.External.Chord.PacketTest
