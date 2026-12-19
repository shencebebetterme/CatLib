/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:43:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMixing

/-! # Intertwining two orders of the crossing product by every active motion -/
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



def exchangeWord (n r : ℕ) (l p q c : S) :=
  (bothEnds n r c l)⁻¹ * (bothEnds n r p c * bothEnds n r q l)

def reverseWord (n r : ℕ) (l p q c : S) :=
  (bothEnds n r c l)⁻¹ * (bothEnds n r q l * bothEnds n r p c)

private theorem middle {G : Type} [Group G] {R A Z M : G}
    (law : R * M * R⁻¹ = A * Z⁻¹ * M * A⁻¹ * Z) :
    R⁻¹ * (A * Z⁻¹) * M = M * (R⁻¹ * (Z⁻¹ * A)) := by
  calc
    _ = R⁻¹ * (A * Z⁻¹ * M * A⁻¹ * Z) * (Z⁻¹ * A) := by group
    _ = _ := by rw [← law]; group

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w six in
theorem side_linear {a d : S} (ad : CyclicGap a d) : B.ρ (T a d) = 1 := by
  have fix (v : B) : transform b (T a d) v = v :=
    affine_fixed (by rw [w.side_next six ad,LinearMap.zero_apply])
  ext v
  change B.ρ (T a d) v = v
  rw [← sub_zero v,← difference b,fix,fix]

include w six pq qc first last in
theorem exchange_intertwines (i : S) (ip : i ≠ p) (iq : i ≠ q) :
    B.ρ (exchangeWord n r l p q c) * B.ρ (D i) =
      B.ρ (D i) * B.ρ (reverseWord n r l p q c) := by
  have pl := (pq.lt.trans qc.lt).trans_le (last c)
  have lp : CyclicGap l p := .inr ⟨pl,fun i => ⟨first i,last i⟩⟩
  have ge : c ≤ i := by
    have := pq.out i
    have := qc.out i
    have := first i
    grind
  have law : T c l * D i * (T c l)⁻¹ = D c * (D l)⁻¹ * D i * (D c)⁻¹ * D l := by
    by_cases endpt : i = c ∨ i = l
    · have co : Commute (T c l) (D i) := by
        apply Commute.mul_right
        · apply commute_of_separated w.ok; unfold Separated; grind
        apply Commute.inv_right
        apply commute_of_separated w.ok; unfold Separated; grind
      rw [co.eq,mul_inv_cancel_right]
      rcases endpt with e|e <;> rw [e] <;> group
    exact crossing_motion w.ok (.inr (.inr (.inr
      ⟨pq.lt,qc.lt,lt_of_le_of_ne ge (by grind),lt_of_le_of_ne (last i) (by grind)⟩)))
  have inv {a d : S} (ad : CyclicGap a d) : B.ρ (T a d)⁻¹ = 1 := by
    have eq := map_mul B.ρ (T a d) (T a d)⁻¹
    rw [mul_inv_cancel,map_one,side_linear w six ad,one_mul] at eq
    exact eq.symm
  have left : B.ρ (D c) = B.ρ (T p c) := by
    rw [packetStep,both_swap n r c p,both_swap n r c q,map_mul,inv (.inl qc),mul_one]
  have right : B.ρ (D l)⁻¹ = B.ρ (T q l) := by
    rw [packetStep,mul_inv_rev,inv_inv,both_swap n r l q,map_mul,inv lp,mul_one]
  have eq := congrArg B.ρ (middle law)
  simp only [map_mul,left,right] at eq
  simpa only [exchangeWord,reverseWord,map_mul] using eq

theorem product_period (ok : S ⊆ Finset.Icc 1 n) (hp : p < q) (hq : q < c) (hc : c < l) :
    (T p c * T q l)^r = 1 := by
  apply Subtype.ext
  rw [both_lt (hp.trans hq),both_lt (hq.trans hc),Subgroup.coe_pow,Subgroup.coe_mul,
    edge_val _ _ (hp.trans hq),edge_val _ _ (hq.trans hc),reorder_one,reorder_one]
  exact Hodge.Packets.between_overlap r (i := p.val) (j := q.val) (k := c.val)
    (l := l.val) hp hq hc (Finset.mem_Icc.mp (ok l.property)).2

end CatLib.Frobenius.External.Chord.PacketTest
