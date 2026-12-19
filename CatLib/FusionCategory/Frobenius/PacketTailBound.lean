/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:13:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTail

/-! # A family of simultaneous tests using additional twists -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem count {X Y V : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {k : ℕ} {F : ((Fin k → X) × Y) →ₗ[ℂ] V} (inj : Function.Injective F) :
    k * finrank ℂ X + finrank ℂ Y ≤ finrank ℂ V := by
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [finrank_prod,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using h

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q

open Defect

def EnoughTail : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) → ∀ A : Set (S × S),
    finrank ℂ (tailMaps B p q A) + finrank ℂ (allValues B p q) ≤
      finrank ℂ (tailValues B p q A)

theorem EnoughTail.basic (h : EnoughTail B) : EnoughValues B := by
  intro i j k ij jk start
  have t := h i j k ij jk start ∅
  rw [tailValues_empty,tailMaps_empty,finrank_top] at t
  exact t

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)
    (A : Set (S × S))

include ok size hr irr pq qc first

/-- Restricting both the coefficient maps and the range of the
evaluations preserves the dimension estimate. -/
theorem projected_space (L : Submodule ℂ (commutant B p q)) (Z : Submodule ℂ B)
    (base : allValues B p q ≤ Z)
    (test : ∀ (s : Defect.Section B) (f : L) (t : compatible s p q), f.val.val t.val.1 ∈ Z) :
    finrank ℂ (invisible B) * finrank ℂ L + finrank ℂ (allValues B p q) ≤ finrank ℂ Z := by
  let : (N).Normal := packet_normal ok pq hr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  let := Defect.finite B ok size hr irr
  obtain ⟨s⟩ := hasSection B
  let e := finBasis ℂ (invisible B)
  let ι := Fin (finrank ℂ (invisible B))
  let M (i : S) := B.ρ (D i)
  obtain ⟨u,hu,F,hF,formula⟩ := projected_formula (M := M) ok size hr irr pq s e qc first
    (canLift_of_semisimple (part B N) ss)
  let C := allValues B p q
  let inc : ((ι → L) × ↥C) →ₗ[ℂ] ((ι → commutant B p q) × ↥C) := {
    toFun t := (fun i => (t.1 i).val,t.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective inc := by
    intro x y eq
    have snd := congrArg Prod.snd eq
    exact Prod.ext (funext fun i => Subtype.ext (congrFun (congrArg Prod.fst eq) i)) snd
  let G := (localValues B p q).subtype.comp (F.comp inc)
  have mem (t : (ι → L) × ↥C) : G t ∈ Z := by
    change (F (inc t)).val ∈ _
    rw [formula]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ =>
      test s (t.1 i) ⟨_,hu i⟩)
      (base t.2.property)
  have hinj : Function.Injective (G.codRestrict _ mem) := by
    intro x y h
    have val := congrArg Subtype.val h
    exact inj (hF (Subtype.ext val))
  exact count (X := ↥L) (Y := ↥C) (k := finrank ℂ (invisible B)) hinj

theorem tail_bound :
    finrank ℂ (invisible B) * finrank ℂ (tailMaps B p q A) + finrank ℂ (allValues B p q) ≤
      finrank ℂ (tailValues B p q A) :=
  projected_space B ok size hr irr pq qc first _ _ (global_tail ok pq first A)
    (projected_tail ok pq first A size)

omit pq qc first in
theorem enough_tail (ne : invisible B ≠ ⊥) : EnoughTail B := by
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr ne
  intro i j k ij jk start F
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
    (tail_bound B ok size hr irr ij jk start F)

theorem detect_tail
    (small : finrank ℂ (tailValues B p q A) < finrank ℂ (tailMaps B p q A) +
      finrank ℂ (allValues B p q)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  have ne : invisible B ≠ ⊥ := by
    intro e
    have h := (invisible_iff B a).mpr loc
    rw [e,Submodule.mem_bot] at h
    exact fail h
  exact small.not_ge (enough_tail B ok size hr irr ne p q c pq qc first A)

end CatLib.Frobenius.External.Chord.PacketTest
