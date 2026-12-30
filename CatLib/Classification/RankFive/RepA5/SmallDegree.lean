/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:32:59 +08:00
-/
module

public import CatLib.Classification.RankFive.RepA5.MomentBounds
public import CatLib.Classification.RankFive.RepA5.Classes
public import CatLib.FusionCategory.Center.InducedUnitAlgebra
public import CatLib.FusionCategory.Grading.CentralPointed
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Center.RestrictionGram
public import CatLib.FusionCategory.Finiteness.IntegralRank
public import CatLib.FusionCategory.Grothendieck.RelabelInvariants

/-! # A small simple object of the icosahedral center

For the character table of the alternating group of degree five, the
restriction Gram matrix permits a shortcut in the dimension-sixty
argument of Etingof, Nikshych and Ostrik, *Weakly group-theoretical
and solvable fusion categories*, Theorem 9.12. The non-vacuum moments
alone force a central simple of dimension below six.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepA5
open CategoryTheory MonoidalCategory FusionTable FusionCenter Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

local notation "R" => IntegralRule.repA5

private def degree (r : Fin 5 → ℕ) := r 0 + 3*(r 1 + r 2) + 4*r 3 + 5*r 4

private theorem small_of_gram {I : Type*} (S : Finset I) (M : I → Fin 5 → ℕ)
    (div : ∀ i ∈ S, degree (M i) ∣ 60)
    (gram : ∀ j k : Fin 5,
      (R).table.unitResidualGram 0 j k = ∑ i ∈ S, M i j * M i k) :
    ∃ i ∈ S, degree (M i) < 6 := by
  have g (j k : Fin 5) : ∑ i ∈ S, (M i j : ℤ) * M i k =
      ((R).table.unitResidualGram 0 j k : ℤ) := by exact_mod_cast (gram j k).symm
  refine small_row (fun i => M i 0) (fun i => M i 1 + M i 2)
    (fun i => M i 3) (fun i => M i 4) div ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Nat.cast_add,mul_add,add_mul,sum_add_distrib,g]
    decide +kernel

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

theorem integral : IsIntegralFusion (C := C) ℂ :=
  (relabels_iff_exists_categoryTable.mpr ⟨e,h⟩).integral_iff.mpr (R).integral_dimensions

variable [Fintype (SimpleClass C)]

local notation "L" => SimpleClass (Center C)

private theorem degree_eq (b : L) :
    fusionFPDim ℂ b.rep =
      (degree (fun i => restrictionCoeff ℂ (Center.forget C) (e i) b) : ℝ) := by
  rw [← fpDim_center_underlying, fusionFPDim_sum_simples, ← e.sum_comp]
  simp only [Fin.sum_univ_five,(R).dimension h]
  change _ = (degree (fun i => Module.finrank ℂ ((e i).rep ⟶ b.rep.1)) : ℝ)
  norm_num [degree,IntegralRule.degrees]
  ring

/-- A nonunit central simple of low dimension, certified by the
restriction Gram matrix without computing the Drinfeld center. -/
theorem small_central_degree :
    ∃ b : L, b ≠ fusionUnitClass ℂ ∧
      ∃ d : ℕ, d < 6 ∧ fusionFPDim ℂ b.rep = d := by
  let := SimpleClass.fintype ℂ (Center C)
  let M : Matrix L (Fin 5) ℕ := fun b i => restrictionCoeff ℂ (Center.forget C) (e i) b
  let u : L := fusionUnitClass ℂ
  let S := univ.erase u
  have full : (R).table.restrictionGram = M.transpose * M := by
    rw [← h]
    exact restrictionGram_eq_transpose_mul ℂ e
  have unit := ((R).laws.simple_labels ℂ e h).1
  have row (i : Fin 5) : M u i = if i = 0 then 1 else 0 := by
    simpa only [← unit,e.injective.eq_iff] using restrictionCoeff_centerUnit ℂ e i
  have total : fusionGlobalFPDim (C := C) ℂ = (60 : ℕ) := (R).total h
  have div : ∀ i ∈ S, degree (M i) ∣ 60 :=
    fun i _ => Restriction.simple_fpDim_dvd total i (degree_eq h i)
  obtain ⟨b,hb,small⟩ := small_of_gram S M div (unitResidualGram_eq_erase full row)
  exact ⟨b,(mem_erase.mp hb).1,degree (M b),small,degree_eq h b⟩

private theorem vacuum_bound (b : L) : Restriction.vacuum b ≤ 1 := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,_⟩ := BalancedCover.spherical_of_weaklyIntegral C
    (IsIntegralFusion.isWeaklyIntegral ℂ (integral h))
  have comm (i j l : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep := by
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨l,rfl⟩ := e.surjective l
    change categoryTable ℂ e i j l = categoryTable ℂ e j i l
    rw [h]
    exact (by decide +kernel : ∀ i j l, (R).table i j l = (R).table j i l) i j l
  rw [← Restriction.vacuum_induction, (InducedUnit.multiplicities p comm).2 b]
  split <;> decide

/-- Restriction cannot carry a nontrivial central simple to a sum of
copies of the unit. The vacuum is multiplicity-free, and the unit
has a unique lift by diagonal support. -/
theorem nontrivial_restriction (b : L) (nb : b ≠ fusionUnitClass ℂ) :
    1 < fusionFPDim ℂ b.rep ∧
    ∃ i : Fin 5, i ≠ 0 ∧ ∃ f : (e i).rep ⟶ b.rep.1, f ≠ 0 := by
  let r := fun i => restrictionCoeff ℂ (Center.forget C) (e i) b
  have vac : r 0 = Restriction.vacuum b := by
    unfold r
    rw [((R).laws.simple_labels ℂ e h).1]
    rfl
  have eq : fusionFPDim ℂ b.rep = (degree r : ℝ) := degree_eq h b
  have big : 1 < degree r := by
    by_contra! small
    have le : fusionFPDim ℂ b.rep.1 ≤ 1 := by
      rw [fpDim_center_underlying,eq]
      exact_mod_cast small
    have pos : 0 < degree r := by
      rw [← Nat.cast_pos (α := ℝ), ← eq, ← fpDim_center_underlying]
      refine lt_of_lt_of_le zero_lt_one (one_le_fusionFPDim_of_nonzero ℂ b.rep.1 ?_)
      intro z
      apply id_nonzero b.rep
      apply (Center.forget C).map_injective
      change 𝟙 b.rep.1 = 0
      exact z.eq_of_src _ _
    have m : 0 < r 0 := by unfold degree at pos small; omega
    rw [vac,Restriction.vacuum_eq] at m
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp m
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    let := mono_of_nonzero_from_simple hf
    let : IsIso f := by
      by_contra ne
      have gap := (fusionFPDim_gap_of_mono ℂ f ne).trans le
      rw [fusionFPDim_unit] at gap
      norm_num at gap
    obtain ⟨u⟩ := support.unit_lift h b.rep (asIso f).symm
    exact nb (SimpleClass.eq_of_iso (u ≪≫ (fusionUnitClassRepIso ℂ).symm))
  refine ⟨by rw [eq]; exact_mod_cast big, ?_⟩
  have hi : ∃ i : Fin 5, i ≠ 0 ∧ 0 < r i := by
    by_contra! none
    have zer (i : Fin 5) (ne : i ≠ 0) : r i = 0 := Nat.eq_zero_of_le_zero (none i ne)
    have q := vac.le.trans (vacuum_bound h b)
    rw [degree,zer 1 (by decide),zer 2 (by decide),zer 3 (by decide),zer 4 (by decide)] at big
    omega
  obtain ⟨i,ne,occ⟩ := hi
  change 0 < Module.finrank ℂ ((e i).rep ⟶ b.rep.1) at occ
  obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp occ
  exact ⟨i,ne,f,nz⟩

end CatLib.RankFive.RepA5
