/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:31:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketShear

/-! # An explicit infinite-order commutator at minimal tail dimension -/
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


def crossingWord (n r : ℕ) (l p q c : S) :=
  bothEnds n r p c * bothEnds n r q l * (bothEnds n r q l * bothEnds n r p c)⁻¹

def HasShear (l p q c : S) : Prop :=
  ∃ v ∈ fixed B p q, ∃ d ∈ imageSum B l p q c, d ≠ 0 ∧
    B.ρ (crossingWord n r l p q c) v = v+d ∧ B.ρ (crossingWord n r l p q c) d = d

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w six in
private theorem opposite_move (h : Four l p q c) :
    ∃ v ∈ fixed B p q, B.ρ (T q l) v = v ∧ B.ρ (T p c) v ≠ v := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have dim := refined_bound w six h
  have ne : refined B p q c l ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨u,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨v,⟨hv,fix⟩,rfl⟩ := mem.2
  exact ⟨v,hv,sub_eq_zero.mp fix,sub_ne_zero.mp nz⟩

include w six pq qc first last in
theorem crossing_shear (small : finrank ℂ (fixed B p q) ≤ finrank ℂ (jointFixed B l p q c) + 2) :
    HasShear B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have bound := triple_bound w six pq qc first last
  have dim : finrank ℂ (imageSum B l p q c) ≤ 1 := by omega
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have four : Four l p q c := .inl ⟨lp,.inl pq,.inl qc⟩
  obtain ⟨v,hv,fix,moved⟩ := opposite_move w six four.reverse
  have mem : v ∈ fixed B p q := fun i j ip jp iq jq => hv i j iq jq ip jp
  apply line_shear B.ρ (a := T p c) (b := T q l) dim (image_sum_le B w.ok pq qc first last)
    _ _ (opposite_move w six four) ⟨v,mem,fix,moved⟩ _ w.level
  · intro z hz
    exact Submodule.mem_sup_left ⟨z,hz,rfl⟩
  · intro z hz
    exact Submodule.mem_sup_right ⟨z,hz,rfl⟩
  rw [both_period w.ok,map_one]

omit [FiniteDimensional ℂ B] in
theorem HasShear.infinite (h : HasShear B l p q c) :
    ∃ v ∈ fixed B p q, ∀ m : ℕ, 0 < m → B.ρ (crossingWord n r l p q c ^ m) v ≠ v := by
  obtain ⟨v,hv,d,_,ne,step,fix⟩ := h
  exact ⟨v,hv,shear_infinite B.ρ step fix ne⟩

include six pq qc first last in
theorem detect_commutator (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible)
    (small : finrank ℂ (fixed B p q) ≤ finrank ℂ (jointFixed B l p q c) + 2)
    (per : ∀ v ∈ fixed B p q, ∃ m : ℕ, 0 < m ∧ B.ρ (crossingWord n r l p q c ^ m) v = v) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose y hy using omitted B a ok (by omega) loc
  have u : WindowWitness B a y := ⟨hr,ok,by omega,irr,loc,fail,hy⟩
  obtain ⟨v,hv,never⟩ := (crossing_shear u six pq qc first last small).infinite
  obtain ⟨m,hm,e⟩ := per v hv
  exact never m hm e

end CatLib.Frobenius.External.Chord.PacketTest
