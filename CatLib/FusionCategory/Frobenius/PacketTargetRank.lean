/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:55:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRecutAction

/-! # Independent projected targets after changing the packet generators -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

variable {B} [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (qc : Gap q c) (first : ∀ j : S, p ≤ j)
include ok size hr irr pq qc first

/-- It suffices to test an injective family of intertwiners into a changed
tuple. The vectors tested on all members of this family are the same. -/
theorem target_rank {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (F : E →ₗ[ℂ] intertwining B p q M) (inj : Function.Injective F)
    (Z : Submodule ℂ W) (mem : ∀ f : E, ∀ u ∈ localValues B p q, (F f).val u ∈ Z) :
    finrank ℂ (invisible B) * finrank ℂ E ≤ finrank ℂ Z := by
  let := Defect.finite B ok size hr irr
  obtain ⟨s⟩ := hasSection B
  let ι := Fin (finrank ℂ (invisible B))
  let e := finBasis ℂ (invisible B)
  have ex (i : ι) : ∃ u : B, (u,e i) ∈ compatible s p q := by
    obtain ⟨t,ht⟩ := snd_onto s ok size hr irr pq qc first (e i)
    change t.val.2 = e i at ht
    exact ⟨t.val.1,by rw [← ht]; exact t.property⟩
  choose u hu using ex
  choose y hy using (show ∀ i : ι, ∃ v : B, ∀ j ∈ active p q,
    B.ρ (D j) v - v = u i + s.lift (e i) (D j) from hu)
  let L : (ι → E) →ₗ[ℂ] W := {
    toFun f := ∑ i, (F (f i)).val (u i)
    map_add' _ _ := by simp [Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.smul_sum] }
  have sub (f) : L f ∈ Z :=
    by
      change (∑ i, (F (f i)).val (u i)) ∈ Z
      exact Z.sum_mem fun i _ => mem (f i) (u i) (into_local s ok size ⟨_,hu i⟩)
  have h : Function.Injective (L.codRestrict Z sub) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have z : (∑ i, (F (f i)).val (u i)) = 0 := congrArg Subtype.val hf
    have a : (fun i => F (f i)) = 0 := by
      apply family_zero ok size hr irr pq s e _ y
      intro j
      by_cases off : j = p ∨ j = q
      · apply Finset.sum_eq_zero
        intro i _
        obtain ⟨x,w⟩ := witness s ok size hr irr (e.ne_zero i)
        rw [inactive w pq j off,sub_self,map_zero]
      have hj : j ∈ active p q := by simp [active,(not_or.mp off).1,(not_or.mp off).2]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
      apply congrArg (F (f i)).val
      change B.ρ (D j) (y i) - s.lift (e i) (D j) - y i = u i
      rw [sub_right_comm,hy i j hj,add_sub_cancel_right]
    funext i
    exact inj ((congrFun a i).trans (map_zero F).symm)
  simpa only [ι,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] using LinearMap.finrank_le_finrank_of_injective h

theorem deleted_rank (M : S → End ℂ W) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) ≤
      finrank ℂ (deletedValues p q M) :=
  target_rank ok size hr irr pq qc first (LinearMap.id : Module.End ℂ (intertwining B p q M))
    Function.injective_id _ (fun f _ h => push_value f h)

end CatLib.Frobenius.External.Chord.PacketTest
