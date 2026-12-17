/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:34:05 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.IsingCharge
public import CatLib.FusionCategory.ModularHeight.PowerBound
public import CatLib.FusionCategory.ModularHeight.BlockGram

/-! # Recovering the fermion and spin rows at type A₃, level four

The spin twist occurs on the single label 111. In the fermion column the
four possible labels have two different dimensions. A doubled constituent
would have the wrong dimension, forcing all four multiplicities to be one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory FusionCenter ModularHeight
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Dynkin labels encoded as three decimal digits. -/
def table : Fin 3 → List ℕ
  | 0 => [0,210,12,40]
  | 1 => [101,400,121,4]
  | 2 => [111,111]

def vacuum (a : Label) : ℕ := if a = empty ∨ a = boson ∨ a = adjointWeight ∨
    a = adjointComplement then 1 else 0

theorem vacuum_table : ∀ a : Label, vacuum a = (table 0).count (code a) := by decide +kernel

private def linearDim : Coeff →+ ℝ where
  toFun := val
  map_zero' := by simp [val]
  map_add' := by intros; simp [val]; ring

theorem vacuum_fpDim {A : S}
    (h : ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) = vacuum a) :
    fusionFPDim ℂ A = 2 + 2 * dim adjointWeight := by
  let := SimpleClass.fintype ℂ S
  have tot : ∑ a : Label, vacuum a • coeff a = (8,4,0,0) := by decide +kernel
  rw [fusionFPDim_sum_simples, ← Equiv.sum_comp labels]
  change ∑ a : Label, (Module.finrank ℂ ((labels a).rep ⟶ A) : ℝ) * dim a = _
  have eq (a) : (vacuum a : ℝ) * dim a = linearDim (vacuum a • coeff a) := by
    rw [dim_eq, map_nsmul, nsmul_eq_mul]; rfl
  simp only [h,eq,← map_sum,tot]
  rw [dim_eq,show coeff adjointWeight = (3,2,0,0) by decide]
  norm_num [linearDim,val]
  ring

theorem vacuum_norm {A : S}
    (h : ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) = vacuum a) :
    Module.finrank ℂ (A ⟶ A) = 4 := by
  let := SimpleClass.fintype ℂ S
  rw [← sum_multiplicity_sq, ← Equiv.sum_comp labels]
  simp only [h]
  decide +kernel

private theorem twist_occurs {Y : S} {z : ℂ} (hy : R.θ.hom.app Y = z • 𝟙 Y)
    (a : Label) (ha : Module.finrank ℂ ((labels a).rep ⟶ Y) ≠ 0) : a.twist = z := by
  have tw : R.θ.hom.app (labels a).rep = a.twist • 𝟙 _ := by
    rw [← (quantumModel typeA 4).twistScalar_eq a]
    exact (twistScalar_smul_id ℂ _ _).symm
  by_contra ne
  exact ha (hom_zero_of_scalar_ne R.θ.hom tw hy ne)

private theorem phase_support (a : Label) {n : ℕ} (hn : n < 64) (h : a.twist = q ^ n) :
    exponent a % 64 = n := by
  rw [twist_pow,qmod] at h
  exact q_prim.pow_inj (Nat.mod_lt _ (by decide)) hn h

theorem spin_table {Y : S} (hy : R.θ.hom.app Y = Ising.ζ ^ 15 • 𝟙 Y)
    (norm : Module.finrank ℂ (Y ⟶ Y) = 4) :
    ∀ a, Module.finrank ℂ ((labels a).rep ⟶ Y) = (table 2).count (code a) := by
  let := SimpleClass.fintype ℂ S
  let m := fun a => Module.finrank ℂ ((labels a).rep ⟶ Y)
  have supp (a) (ne : m a ≠ 0) : a = rho := by
    have eq := phase_support a (by decide : 60 < 64) ((twist_occurs hy a ne).trans q_sixty.symm)
    exact (show ∀ a, exponent a % 64 = 60 → a = rho by decide +kernel) a eq
  have sum : ∑ a : Label, m a ^ 2 = 4 :=
    (labels.sum_comp (fun i => Module.finrank ℂ (i.rep ⟶ Y) ^ 2)).trans
      ((sum_multiplicity_sq Y).trans norm)
  rw [Finset.sum_eq_single rho (fun a _ h => by rw [not_ne_iff.mp (mt (supp a) h)]; simp)
    (by simp)] at sum
  have two : m rho = 2 := by nlinarith
  intro a
  rw [(show ∀ b : Label, (table 2).count (code b) = if b = rho then 2 else 0 by decide +kernel) a]
  split
  · subst a; exact two
  · exact not_ne_iff.mp (mt (supp a) (by assumption))

private def oneZeroOne : Label := ⟨![1,0,1],by decide⟩
private def oneTwoOne : Label := ⟨![1,2,1],by decide⟩
private def lastCurrent : Label := ⟨![0,0,4],by decide⟩

private theorem four_once (a b c d : ℕ) (n : a^2+b^2+c^2+d^2=4)
    (h : a * (3 + 2*y) + b + c * (3 + 2*y) + d = 2 + 2*(3 + 2*y)) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have cases : (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
      (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) := by
    have ha : a ≤ 2 := by nlinarith
    have hb : b ≤ 2 := by nlinarith
    have hc : c ≤ 2 := by nlinarith
    have hd : d ≤ 2 := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega
  rcases cases with ok|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ok
  all_goals norm_num at h
  all_goals linarith [y_pos]

theorem fermion_table {Y : S} (hy : R.θ.hom.app Y = (-1 : ℂ) • 𝟙 Y)
    (norm : Module.finrank ℂ (Y ⟶ Y) = 4)
    (fp : fusionFPDim ℂ Y = 2 + 2 * dim adjointWeight) :
    ∀ a, Module.finrank ℂ ((labels a).rep ⟶ Y) = (table 1).count (code a) := by
  let := SimpleClass.fintype ℂ S
  let m := fun a => Module.finrank ℂ ((labels a).rep ⟶ Y)
  let t : Finset Label := {oneZeroOne,current,oneTwoOne,lastCurrent}
  have supp (a) (ne : m a ≠ 0) : a ∈ t := by
    have eq := phase_support a (by decide : 32 < 64) ((twist_occurs hy a ne).trans q32.symm)
    exact (show ∀ a, exponent a % 64 = 32 → a ∈ t by decide +kernel) a eq
  have sum : ∑ a ∈ t, m a ^ 2 = 4 := by
    rw [Finset.sum_subset (Finset.subset_univ t) (by
      intro a _ ha
      rw [not_ne_iff.mp (mt (supp a) ha)]; simp)]
    exact (labels.sum_comp (fun i => Module.finrank ℂ (i.rep ⟶ Y) ^ 2)).trans
      ((sum_multiplicity_sq Y).trans norm)
  have dims : ∑ a ∈ t, (m a : ℝ) * dim a = 2 + 2 * dim adjointWeight := by
    rw [Finset.sum_subset (Finset.subset_univ t) (by
      intro a _ ha
      rw [not_ne_iff.mp (mt (supp a) ha)]; simp)]
    rw [fusionFPDim_sum_simples, ← Equiv.sum_comp labels] at fp
    exact fp
  unfold t at sum dims
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton] at sum dims
  rw [dim_eq, dim_eq, dim_eq, dim_eq, dim_eq,
    show coeff oneZeroOne = (3,2,0,0) by decide,
    show coeff current = (1,0,0,0) by decide,
    show coeff oneTwoOne = (3,2,0,0) by decide,
    show coeff lastCurrent = (1,0,0,0) by decide,
    show coeff adjointWeight = (3,2,0,0) by decide] at dims
  norm_num [val] at dims
  obtain ⟨e₁,e₂,e₃,e₄⟩ := four_once (m oneZeroOne) (m current) (m oneTwoOne) (m lastCurrent)
    (by simpa only [add_assoc] using sum) (by simpa only [add_assoc] using dims)
  intro a
  rw [(show ∀ b : Label, (table 1).count (code b) = if b ∈ t then 1 else 0 by decide +kernel) a]
  split
  · rename_i h
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  · exact not_ne_iff.mp (mt (supp a) (by assumption))

end CatLib.WZW.SpecialLinearFour
