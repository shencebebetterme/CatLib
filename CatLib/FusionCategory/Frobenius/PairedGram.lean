/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:08:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DegreeTwoGenerator
public import CatLib.FusionRing.Grading.Neutral

/-! # Paired Gram bounds in the odd component

Every central row above an odd label occurs again with the same
multiplicities and the opposite twist. No such row can involve a
neutral label. The excess over multiplicity one therefore contributes
at most half the former quadratic error to the diagonal Gram bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem paired_squares {J : Type*} (S : Finset J) (u : J → ℕ)
    (pos : ∀ j ∈ S, u j ≠ 0)
    (pair : ∀ j ∈ S, ∃ k ∈ S, j ≠ k ∧ u k = u j)
    (m L : ℕ) (count : m ≤ S.card) (total : ∑ j ∈ S, u j ≤ L) :
    m ≤ L ∧ 2 * ((∑ j ∈ S, u j * u j) + m) ≤ (L - m)^2 + 4 * L := by
  let f j := u j - 1
  have split (j) (hj : j ∈ S) : u j = f j + 1 := (Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr (pos j hj))).symm
  have t : (∑ j ∈ S, f j) + S.card ≤ L := by
    convert total using 1
    conv_rhs => rw [Finset.sum_congr rfl split, Finset.sum_add_distrib]
    simp
  have diag : (∑ j ∈ S, u j * u j) =
      (∑ j ∈ S, f j ^ 2) + 2 * ∑ j ∈ S, f j + S.card := by
    have e : S.card = ∑ _j ∈ S, (1 : ℕ) := by simp
    rw [e,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [split j hj]; ring
  have sq : 2 * ∑ j ∈ S, f j ^ 2 ≤ (L - m)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left (show ∑ j ∈ S, f j ≤ L - m by omega) 2)
    rw [Finset.mul_sum,sq,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨k,hk,ne,eq⟩ := pair j hj
    have lo : 2 * f j ≤ ∑ y ∈ S, f y := by
      have sub : ({j,k} : Finset J) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact hj
        exact (Finset.mem_singleton.mp h).symm ▸ hk
      have h := Finset.sum_le_sum_of_subset (f := f) sub
      rwa [Finset.sum_pair ne,show f k = f j by simp [f,eq],← two_mul] at h
    rw [sq,← mul_assoc,mul_comm (2 * f j)]
    exact Nat.mul_le_mul_left _ lo
  omega

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C

theorem degree_of_terminal {n : ℕ} (stable : Stable C n) {i j : I} (h : j ∈ piece C n i) :
    (γ).degree j = (γ).degree i := by
  let R := fusionBasedRingData (C := C) ℂ
  obtain ⟨a,ha,occ⟩ := h
  have neutral : (γ).degree a = 1 := by
    apply (R.universalDegree_eq_one_iff (fusionBasedRingData_isFusion ℂ).2 a).mpr
    rw [← stable] at ha
    refine R.generated_subset (closed_ad R Set.univ) ?_ ha
    rintro l ⟨u,_,hu⟩
    exact .of_mem ⟨u,Set.mem_univ _,hu⟩
  rw [(γ).mul_degree a i j occ,neutral,one_mul]

theorem disjoint_terminal {n : ℕ} (stable : Stable C n)
    (i : I) (gen : IsTensorGenerator i.rep) (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) :
    Disjoint (piece C n i) (piece C n (fusionUnitClass ℂ)) := by
  refine Set.disjoint_left.mpr fun j hi hu => generator_nontrivial i gen two ?_
  rw [← degree_of_terminal stable hi,degree_of_terminal stable hu]
  exact (γ).degree_unit

def oddPart (V : Set I) : Set I := {j ∈ V | (γ).degree j ≠ 1}

structure PairedGram (i : I) (V : Set I) (m : ℕ) : Prop where
  count : m ≤ mixedTotal i (oddPart V)
  diagonal : 2 * (mixedGram i i + m) ≤ (mixedTotal i (oddPart V) - m)^2 + 4 * mixedTotal i (oddPart V)

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    {p : PivotalStructure C} {hs : p.IsSpherical}

theorem CenterObstruction.paired {V : Set (SimpleClass C)} (h : CenterObstruction p hs V)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (i : I) (ne : (γ).degree i ≠ 1) {m : ℕ} (hm : m ≤ (spectrum p hs i).card) :
    PairedGram i V m := by
  let S := Finset.univ.filter fun b : J => B i b ≠ 0
  have pos (b) (hb : b ∈ S) : B i b ≠ 0 := (Finset.mem_filter.mp hb).2
  have bound := paired_squares S (B i) pos (by
    intro b hb
    obtain ⟨y,dim,tw⟩ := (paired_row p hs i ne two b (pos b hb)).2
    refine ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dim i).trans_ne (pos b hb)⟩,?_,dim i⟩
    rintro rfl
    have nz := (twistScalar_isOfFinOrder ℂ (ribbonCenterOfSpherical ℂ p hs) b
      (Vafa.simpleTwist_isOfFinOrder ℂ _ b)).isUnit.ne_zero
    exact nz (by linear_combination tw / 2))
    m _ (hm.trans Finset.card_image_le) (total_bound i (oddPart V) S (by
      intro b hb
      obtain ⟨j,hj,occ⟩ := meets_of_row p V b (h.rows b)
      exact ⟨j,⟨hj,(paired_row p hs i ne two b (pos b hb)).1 j occ⟩,occ⟩))
  have diag : mixedGram i i = ∑ b ∈ S, B i b * B i b := by
    rw [mixedGram,← induction_gram_tensor]
    exact (Finset.sum_subset (Finset.subset_univ S) fun b hb h =>
      by simp [show B i b = 0 by simpa [S] using h]).symm
  exact ⟨bound.1,by rw [diag]; exact bound.2⟩

theorem CenterObstruction.odd_four {V : Set (SimpleClass C)} (h : CenterObstruction p hs V)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (i : I) (ne : (γ).degree i ≠ 1) (outside : i ∉ V) : PairedGram i V 4 := by
  apply h.paired two i ne
  have lo := (h.twists i outside).1
  obtain ⟨k,hk⟩ := even_spectrum_of_degree p hs i ne two
  omega

end CatLib.Frobenius.Tower
