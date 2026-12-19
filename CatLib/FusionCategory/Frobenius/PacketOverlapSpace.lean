/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:24:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOverlapBound

/-! # How many separating classes must occur in the overlap -/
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


def separating (p q : S) (Y : Submodule ℂ (B ⧸ allValues B p q)) : Prop :=
  ∀ v : B, (allValues B p q).mkQ v ∈ Y → (allValues B p q).mkQ v ≠ 0 → Separates B p q v

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
include ok size hr irr pq qc first last

/-- The whole missed space embeds as separating classes, simultaneously
for all representatives of each nonzero coset. -/
theorem separating_range :
    ∃ R ≤ sharedQuotient B l p q c, separating B p q R ∧
      finrank ℂ (invisible B) ≤ finrank ℂ R := by
  let := Defect.finite B ok size hr irr
  obtain ⟨F,mem,sep,inj⟩ := separating_section ok size hr irr pq qc first last
  let C := allValues B p q
  let G := C.mkQ.comp F
  refine ⟨LinearMap.range G,?_,?_,LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective G.rangeRestrict from fun _ _ e => inj (congrArg Subtype.val e))⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨F a,mem a,rfl⟩
  rintro v ⟨a,e⟩ ne
  have nz : a ≠ 0 := by
    rintro rfl
    exact ne (e.symm.trans (map_zero G))
  apply separate_shift B (sep a nz)
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub]
  exact sub_eq_zero.mpr e

/-- Apply the dimension formula to a subspace of admissible displacements.
The estimate is simultaneous over the entire packet commutant. -/
theorem separating_inside (Y : Submodule ℂ (B ⧸ allValues B p q))
    (le : Y ≤ sharedQuotient B l p q c) :
    ∃ R ≤ Y, separating B p q R ∧
      finrank ℂ (invisible B) + finrank ℂ Y ≤
        finrank ℂ (sharedQuotient B l p q c) + finrank ℂ R := by
  obtain ⟨A,hA,sep,dim⟩ := separating_range ok size hr irr pq qc first last
  refine ⟨A ⊓ Y,inf_le_right,fun v h => sep v h.1,?_⟩
  have m := Submodule.finrank_mono (sup_le hA le)
  have n := Submodule.finrank_sup_add_finrank_inf_eq A Y
  omega

theorem separating_overlap :
    ∃ R ≤ overlapQuotient B l p q c, separating B p q R ∧
      finrank ℂ (invisible B) ≤ overlapLoss B l p q c + finrank ℂ R := by
  have le : overlapQuotient B l p q c ≤ sharedQuotient B l p q c :=
    Submodule.map_mono inf_le_left
  obtain ⟨R,hR,sep,dim⟩ := separating_inside ok size hr irr pq qc first last _ le
  exact ⟨R,hR,sep,by unfold overlapLoss; omega⟩

omit ok size hr irr in
theorem forced_overlap {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
    (six : 6 ≤ S.card) :
    ∃ R ≤ overlapQuotient B l p q c, separating B p q R ∧
      finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 * finrank ℂ (invisible B) +
        finrank ℂ (jointFixed B l p q c) ≤ finrank ℂ (fixed B p q) + finrank ℂ R := by
  obtain ⟨R,hR,sep,dim⟩ := separating_overlap w.ok w.size w.level w.irr pq qc first last
  have bound := overlap_lower pq qc first last w six
  exact ⟨R,hR,sep,by omega⟩

theorem detect_overlap (six : 6 ≤ S.card)
    (small : finrank ℂ (fixed B p q) <
      finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 + finrank ℂ (jointFixed B l p q c))
    (collapse : correctable B p q (overlapValues B l p q c)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose v hv using omitted B b ok size loc
  have w : WindowWitness B b v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have := triple_of_overlap pq qc first last w six collapse
  omega

end CatLib.Frobenius.External.Chord.PacketTest
