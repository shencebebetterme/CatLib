/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:13:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossingImages

/-! # A third contribution from the exchanged primitive -/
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


variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (size : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w size pq qc first last

/-- Count the two opposite omission errors in the two kernels, then
count the shared displacement in the intersection of the images. -/
theorem triple_bound :
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 * finrank ℂ (invisible B) +
      2 * finrank ℂ (jointFixed B l p q c) + finrank ℂ (imageSum B l p q c) ≤
      2 * finrank ℂ (fixed B p q) := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have four : Four l p q c := .inl ⟨lp,.inl pq,.inl qc⟩
  let H := fixed B p q
  let P := changeMap B p c
  let Q := changeMap B q l
  let K := H ⊓ LinearMap.ker P
  let J := H ⊓ LinearMap.ker Q
  have left : finrank ℂ (fixed B p p) + finrank ℂ (invisible B) ≤ finrank ℂ (J.map P) :=
    (refined_bound w size four).trans (Submodule.finrank_mono inf_le_right)
  have right : finrank ℂ (fixed B q q) + finrank ℂ (invisible B) ≤ finrank ℂ (K.map Q) := by
    have sw : fixed B q p = H := by
      ext v
      exact ⟨fun h a d ap dp aq dq => h a d aq dq ap dp,fun h a d aq dq ap dp => h a d ap dp aq dq⟩
    have h := refined_bound w size four.reverse
    unfold refined oppositeFixed at h
    rw [sw] at h
    exact h.trans (Submodule.finrank_mono inf_le_right)
  have a := image_dimension J P
  have j : J ⊓ LinearMap.ker P = jointFixed B l p q c := by
    unfold J H P Q jointFixed
    rw [inf_right_comm]
  rw [j] at a
  have d := image_dimension K Q
  change finrank ℂ (K.map Q) + finrank ℂ (jointFixed B l p q c) = finrank ℂ K at d
  have pc : finrank ℂ (H.map P) + finrank ℂ K = finrank ℂ H := image_dimension H P
  have ql : finrank ℂ (H.map Q) + finrank ℂ J = finrank ℂ H := image_dimension H Q
  have both := Submodule.finrank_sup_add_finrank_inf_eq (H.map P) (H.map Q)
  have inter : finrank ℂ (crossingValues B l p q c) ≤ finrank ℂ ↥(H.map P ⊓ H.map Q) :=
    Submodule.finrank_mono (crossing_images B w.ok pq qc l)
  have dim := crossing_rank B l p q c
  have rank := product_bound w.ok w.size w.level w.irr pq qc first last
  change _ + finrank ℂ ↥(H.map P ⊔ H.map Q) ≤ 2 * finrank ℂ H
  omega

/-- If the two images and common fixed vectors span the tail fixed space,
the third contribution costs a full extra copy of the kernel. -/
theorem triple_of_span
    (span : fixed B p q ≤ imageSum B l p q c ⊔ jointFixed B l p q c) :
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 * finrank ℂ (invisible B) +
      finrank ℂ (jointFixed B l p q c) ≤ finrank ℂ (fixed B p q) := by
  have dim := Submodule.finrank_mono span
  have add := Submodule.finrank_sup_add_finrank_inf_eq (imageSum B l p q c) (jointFixed B l p q c)
  have bound := triple_bound w size pq qc first last
  omega

end CatLib.Frobenius.External.Chord.PacketTest
