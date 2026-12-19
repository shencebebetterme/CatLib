/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:29:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossingOrbit

/-! # Unbounded crossing orbits when the third contribution is missing -/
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


def smallTail (l p q c : S) : Prop :=
  finrank ℂ (fixed B p q) < finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 +
    finrank ℂ (jointFixed B l p q c)

def infiniteCrossing (l p q c : S) : Prop :=
  ∃ v ∈ fixed B p q, (Set.range fun g : crossingGroup n r l p q c => B.ρ g.val v).Infinite

variable [FiniteDimensional ℂ B]

theorem infinite_of_unbounded (h : UnboundedCrossing B l p q c) :
    infiniteCrossing B l p q c := by
  let H := fixed B p q
  let ι := Fin (finrank ℂ H)
  let L : ↥H ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
    (finBasis ℂ H).equivFun.trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  obtain ⟨v,above⟩ := h _ L
  refine ⟨v.val,v.property,fun small => ?_⟩
  let A := Set.range fun g : crossingGroup n r l p q c => B.ρ g.val v.val
  have fin : (H.subtype ⁻¹' A).Finite := Set.Finite.preimage H.subtype_injective.injOn small
  obtain ⟨C,hC⟩ := (fin.image (fun u => ‖L u‖)).bddAbove
  obtain ⟨g,u,e,lt⟩ := above C
  exact lt.not_ge (hC (Set.mem_image_of_mem _ (show u ∈ H.subtype ⁻¹' A from ⟨g,e⟩)))

variable {B} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
    (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include w six pq qc first last

theorem triple_of_bounded (bdd : ¬ UnboundedCrossing B l p q c) :
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 * finrank ℂ (invisible B) +
      finrank ℂ (jointFixed B l p q c) ≤ finrank ℂ (fixed B p q) :=
  triple_of_span w six pq qc first last (span_of_bounded_crossing B w.ok pq qc first last bdd)

theorem tight_unbounded (small : smallTail B l p q c) : UnboundedCrossing B l p q c := by
  by_contra bdd
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have bound := triple_of_bounded w six pq qc first last bdd
  unfold smallTail at small
  omega

/-- The two opposite errors and the joint kernel already account for all
directions. In particular the shared displacement satisfies both omission tests. -/
theorem tight_equalities (small : smallTail B l p q c) :
    finrank ℂ (invisible B) = 1 ∧
    finrank ℂ (refined B p q c l) = finrank ℂ (fixed B p p) + 1 ∧
    finrank ℂ (refined B q p l c) = finrank ℂ (fixed B q q) + 1 ∧
    sharedValues B l p q c = overlapValues B l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have four : Four l p q c := .inl ⟨lp,.inl pq,.inl qc⟩
  have left := refined_bound w six four
  have right := refined_bound w six four.reverse
  have bound := overlap_count B l p q c
  have le : overlapValues B l p q c ≤ sharedValues B l p q c := inf_le_left
  have dim := Submodule.finrank_mono le
  unfold smallTail at small
  refine ⟨by omega,by omega,by omega,Eq.symm ?_⟩
  exact Submodule.eq_of_le_of_finrank_le le (by omega)

omit w in
theorem detect_bounded_crossing (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (small : smallTail B l p q c)
    (bdd : ¬ UnboundedCrossing B l p q c) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok (by omega) loc
  have u : WindowWitness B a v := ⟨hr,ok,by omega,irr,loc,fail,hv⟩
  exact bdd (tight_unbounded u six pq qc first last small)

end CatLib.Frobenius.External.Chord.PacketTest
