/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:16:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitRestrictions

/-! # Mixed Gram inequalities for terminal obstructions

Let m count distinct twists above i, and let L count intertwiners from
left multiplication by i to right multiplication by exceptional labels.
Each central constituent over i has to contribute to L. Deleting the
tensor unit can lose at most one distinct twist. Concentrating all the
excess multiplicity in one constituent bounds the diagonal Gram entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem squares_bound {J : Type*} (S : Finset J) (u : J → ℕ)
    (pos : ∀ j ∈ S, u j ≠ 0) (m L : ℕ) (count : m ≤ S.card)
    (total : ∑ j ∈ S, u j ≤ L) :
    m ≤ L ∧ (∑ j ∈ S, u j * u j) + m ≤ (L - m)^2 + 2 * L := by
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
  have sq := (Finset.sum_sq_le_sq_sum_of_nonneg (s := S) (f := f) fun _ _ => Nat.zero_le _).trans
    (Nat.pow_le_pow_left (show ∑ j ∈ S, f j ≤ L - m by omega) 2)
  omega

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)

/-- A fusion-table entry, computable by the inner product of the two
multiplication matrices, even when the ring is noncommutative. -/
def mixedGram (i j : I) : ℕ :=
  ∑ l : I, Module.finrank ℂ (i.rep ⊗ l.rep ⟶ l.rep ⊗ j.rep)

def mixedTotal (i : I) (V : Set I) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· ∈ V), mixedGram i j

structure GramBound (i : I) (V : Set I) (m : ℕ) : Prop where
  count : m ≤ mixedTotal i V
  diagonal : mixedGram i i + m ≤ (mixedTotal i V - m) ^ 2 + 2 * mixedTotal i V
  away : m ≤ mixedTotal i (V \ {fusionUnitClass ℂ}) + 1

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

private theorem total_bound (i : I) (V : Set I) (S : Finset J)
    (hit : ∀ b ∈ S, ∃ j ∈ V, B j b ≠ 0) :
    ∑ b ∈ S, B i b ≤ mixedTotal i V := by
  unfold mixedTotal mixedGram
  simp_rw [← induction_gram_tensor]
  rw [Finset.sum_comm]
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨j,hj,pos⟩ := hit b hb
  exact (Nat.le_mul_of_pos_right (B i b) (Nat.pos_of_ne_zero pos)).trans
    (Finset.single_le_sum (f := fun j => B i b * B j b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩))

theorem gram_bound (p : PivotalStructure C) (hs : p.IsSpherical)
    (V : Set I) (rows : ∀ b, signedRow p b ∉ relations C V)
    (i : I) (m : ℕ) (hm : m ≤ (spectrum p hs i).card) : GramBound i V m := by
  let S := Finset.univ.filter fun b : J => B i b ≠ 0
  let z := twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs)
  have bound := squares_bound S (B i) (fun _ h => (Finset.mem_filter.mp h).2)
    m (mixedTotal i V) (hm.trans Finset.card_image_le)
    (total_bound i V S fun b _ => meets_of_row p V b (rows b))
  have diag : mixedGram i i = ∑ b ∈ S, B i b * B i b := by
    rw [mixedGram,← induction_gram_tensor]
    exact (Finset.sum_subset (Finset.subset_univ S) fun b hb h =>
      by simp [show B i b = 0 by simpa [S] using h]).symm
  refine ⟨bound.1,by rw [diag]; exact bound.2,?_⟩
  let T := S.filter fun b => z b ≠ 1
  have sub : (spectrum p hs i).erase 1 ⊆ T.image z := by
    intro a ha
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,neq⟩,rfl⟩
  have card := (Finset.pred_card_le_card_erase (s := spectrum p hs i) (a := 1)).trans
    ((Finset.card_le_card sub).trans Finset.card_image_le)
  have total := total_bound i (V \ {fusionUnitClass ℂ}) T (by
    intro b hb
    obtain ⟨j,hj,pos⟩ := meets_of_row p V b (rows b)
    refine ⟨j,⟨hj,?_⟩,pos⟩
    rintro (rfl : j = fusionUnitClass ℂ)
    exact (Finset.mem_filter.mp hb).2 (unit_twist p hs b pos))
  have c : T.card ≤ ∑ b ∈ T, B i b := by
    simpa using Finset.sum_le_sum (s := T) (f := fun _ => 1) (g := B i)
      (fun b hb => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2)
  omega

end CatLib.Frobenius.Tower
