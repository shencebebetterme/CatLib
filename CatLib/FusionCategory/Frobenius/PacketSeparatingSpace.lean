/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:22:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOverlap

/-! # A linear space whose nonzero classes all separate the packet commutant -/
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


def correctable (p q : S) (Y : Submodule ℂ B) : Prop :=
  ∀ u ∈ Y, ∃ f : commutant B p q, f ≠ 0 ∧ f.val u ∈ allValues B p q

theorem separate_shift {v u : B} (h : Separates B p q u) (diff : u-v ∈ allValues B p q) :
    Separates B p q v := by
  intro f hf
  apply h
  have t := push_global f diff
  rw [map_sub] at t
  simpa only [sub_add_cancel] using (allValues B p q).add_mem t hf

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
include ok size hr irr pq qc first last

/-- Choose all exchanged displacements linearly. The choices need only preserve
the shared constraints and the simultaneous equations, so a linear section suffices. -/
theorem separating_section :
    ∃ F : invisible B →ₗ[ℂ] B,
      (∀ a, F a ∈ sharedValues B l p q c) ∧
      (∀ a, a ≠ 0 → Separates B p q (F a)) ∧
      Function.Injective ((allValues B p q).mkQ.comp F) := by
  obtain ⟨s⟩ := hasSection B
  let U := sharedValues B l p q c
  let V := compatible s p q ⊓ U.comap (LinearMap.fst ℂ B (invisible B))
  let π := (LinearMap.snd ℂ B (invisible B)).comp V.subtype
  have onto : Function.Surjective π := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0,(map_zero π).trans ha.symm⟩
    obtain ⟨x,w⟩ := witness s ok size hr irr ha
    obtain ⟨u,mem,y,eq⟩ := with_shared w pq qc first last
    exact ⟨⟨(u,a),⟨y,eq⟩,mem⟩,rfl⟩
  obtain ⟨t,ht⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let F := (LinearMap.fst ℂ B (invisible B)).comp (V.subtype.comp t)
  have eq (a : invisible B) : (F a,a) ∈ compatible s p q := by
    have e : (t a).val.2 = a := LinearMap.congr_fun ht a
    exact (show (F a,(t a).val.2) = (F a,a) from Prod.ext rfl e) ▸
      (show (F a,(t a).val.2) ∈ compatible s p q from (t a).property.1)
  refine ⟨F,fun a => (t a).property.2,?_,(injective_iff_map_eq_zero _).mpr ?_⟩
  · intro a ha
    obtain ⟨x,w⟩ := witness s ok size hr irr ha
    obtain ⟨y,hy⟩ := eq a
    let : (N).Normal := packet_normal ok pq hr
    have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
    exact separate_projection w pq (canLift_of_semisimple (part B N) ss) hy
  intro a ha
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨v,hv⟩ := ha
  have base : (F a,0) ∈ compatible s p q := by
    refine ⟨v,fun i hi => ?_⟩
    change B.ρ _ v - v = F a + s.lift 0 _
    rw [hv i hi,map_zero]
    exact (add_zero _).symm
  have e : (⟨(F a,a),eq a⟩ : compatible s p q) = ⟨(F a,0),base⟩ :=
    fst_inj s ok size hr irr pq rfl
  exact congrArg (fun u : compatible s p q => u.val.2) e

/-- If a packet map kills each value modulo global solutions, allowing
a different nonzero map at each point, all missed classes cost directions
outside this subspace, even after quotienting by global solutions. -/
theorem correctable_bound {Y : Submodule ℂ B} (le : Y ≤ sharedValues B l p q c)
    (h : correctable B p q Y) :
    finrank ℂ (invisible B) + finrank ℂ (Y.map (allValues B p q).mkQ) ≤
      finrank ℂ (sharedQuotient B l p q c) := by
  let := Defect.finite B ok size hr irr
  obtain ⟨F,mem,sep,inj⟩ := separating_section ok size hr irr pq qc first last
  let C := allValues B p q
  let R := C.mkQ.comp F
  let Z := Y.map C.mkQ
  have dis : LinearMap.range R ⊓ Z = ⊥ := by
    apply bot_unique
    rintro u ⟨⟨a,rfl⟩,v,hv,e⟩
    by_cases zero : a = 0
    · rw [zero,map_zero]
      exact Submodule.zero_mem _
    have diff : F a - v ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,e]
      exact sub_self _
    obtain ⟨f,ne,hf⟩ := h v hv
    exact (ne (separate_shift B (sep a zero) diff f hf)).elim
  have sub : LinearMap.range R ⊔ Z ≤ sharedQuotient B l p q c :=
    sup_le (by rintro _ ⟨a,rfl⟩; exact ⟨F a,mem a,rfl⟩) (Submodule.map_mono le)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range R) Z
  rw [dis,finrank_bot,add_zero] at sum
  have dim := Submodule.finrank_mono sub
  rw [sum] at dim
  exact (Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective R.rangeRestrict from fun _ _ e => inj (congrArg Subtype.val e))) _).trans dim

end CatLib.Frobenius.External.Chord.PacketTest
