/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Forms

/-! # Restrictions over the induced unit and residual bounds -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

namespace Data
variable {L : Type*} [Fintype L] (d : Data L)

def extra : Finset L := Finset.univ \ Finset.univ.image d.pick

theorem split {M : Type*} [AddCommMonoid M] (f : L → M) :
    ∑ i, f i = (∑ j : Fin 4, f (d.pick j)) + ∑ i ∈ d.extra, f i := by
  rw [extra,← Finset.sum_image (f := f) d.pick_injective.injOn,
    add_comm,Finset.sum_sdiff (Finset.subset_univ _)]

theorem m_zero {i : L} (h : i ∈ d.extra) : d.m i = 0 := by
  have hz (j) : d.E i j = 0 := d.E_zero i j fun e =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩)
  apply Nat.cast_injective (R := ℂ)
  rw [← d.E_fixed]; simp [hz]

theorem norm_bound (i : L) : -5 ≤ d.gamma i ∧ d.gamma i ≤ 5 := by
  have v := Finset.single_le_sum (f := fun j => d.gamma j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [d.gamma_norm] at v
  constructor <;> nlinarith

def primV : Fin 4 → ℕ := ![0,2,2,1]
def primZ : Fin 4 → ℕ := ![0,2,1,2]
def primH : Fin 4 → ℕ := ![0,8,7,5]
def primBeta : Fin 4 → ℤ := ![1,1,3,0]
def primGamma : Fin 4 → ℤ := ![1,1,0,3]

theorem pick_xy (uq : d.q d.u = W 0 0) (j : Fin 4) :
    d.X (d.pick j) - d.Y (d.pick j) = ![13,5,15,12] j ∧
    2 * d.Y (d.pick j) = ![-8,8,0,0] j := by
  have eq : (d.X (d.pick j) - d.Y (d.pick j) : ℤ) +
      ((2 * d.Y (d.pick j) : ℤ) : ℂ) * (φ : ℂ) =
      ((![13,5,15,12] j : ℤ) : ℂ) + (( ![-8,8,0,0] j : ℤ) : ℂ) * (φ : ℂ) := by
    calc
      _ = 60 * d.q (d.pick j) := by rw [d.q_formula uq]; push_cast; ring
      _ = _ := by rw [d.q_pick]; fin_cases j <;> norm_num [W,A,B] <;> ring
  exact GoldenRatio.coeff (by exact_mod_cast eq)

theorem primary (uq : d.q d.u = W 0 0) (j : Fin 4) :
    d.v (d.pick j) = primV j ∧ d.z (d.pick j) = primZ j ∧ d.h (d.pick j) = primH j ∧
    d.beta (d.pick j) = primBeta j ∧ d.gamma (d.pick j) = primGamma j := by
  have a := d.pick_xy uq j
  have b := d.norm_bound (d.pick j)
  simp only [X,Y,beta,gamma,d.m_pick] at a b ⊢
  fin_cases j <;> norm_num [weights,primV,primZ,primH,primBeta,primGamma] at a b ⊢ <;> omega

theorem beta_pick (uq : d.q d.u = W 0 0) (j : Fin 4) :
    d.beta (d.pick j) = primBeta j := (d.primary uq j).2.2.2.1

theorem gamma_pick (uq : d.q d.u = W 0 0) (j : Fin 4) :
    d.gamma (d.pick j) = primGamma j := (d.primary uq j).2.2.2.2

theorem extra_beta (uq : d.q d.u = W 0 0) : ∑ i ∈ d.extra, d.beta i ^ 2 = 5 := by
  have e := d.beta_norm
  rw [d.split] at e
  norm_num [d.beta_pick uq,Fin.sum_univ_succ,primBeta] at e
  omega

theorem extra_gamma (uq : d.q d.u = W 0 0) : ∑ i ∈ d.extra, d.gamma i ^ 2 = 14 := by
  have e := d.gamma_norm
  rw [d.split] at e
  norm_num [d.gamma_pick uq,Fin.sum_univ_succ,primGamma] at e
  omega

theorem extra_cross (uq : d.q d.u = W 0 0) : ∑ i ∈ d.extra, d.beta i * d.gamma i = -2 := by
  have e := d.beta_gamma
  rw [d.split] at e
  norm_num [d.beta_pick uq,d.gamma_pick uq,Fin.sum_univ_succ,primBeta,primGamma] at e
  omega

theorem extra_v (uq : d.q d.u = W 0 0) : ∑ i ∈ d.extra, d.v i ^ 2 = 27 := by
  have e : ∑ i, d.v i ^ 2 = 36 := by simp only [v,sq,d.gram]; rfl
  have hv (j) := (d.primary uq j).1
  rw [d.split] at e
  norm_num [hv,Fin.sum_univ_succ,primV] at e
  omega

theorem extra_z (uq : d.q d.u = W 0 0) : ∑ i ∈ d.extra, d.z i ^ 2 = 40 := by
  have e : ∑ i, d.z i ^ 2 = 49 := by simp only [z,sq,d.gram]; rfl
  have hz (j) := (d.primary uq j).2.1
  rw [d.split] at e
  norm_num [hz,Fin.sum_univ_succ,primZ] at e
  omega

theorem extra_h (uq : d.q d.u = W 0 0) : ∑ i ∈ d.extra, d.h i ^ 2 = 615 := by
  have e : ∑ i, d.h i ^ 2 = 753 := by simp only [h,sq,d.gram]; rfl
  have hh (j) := (d.primary uq j).2.2.1
  rw [d.split] at e
  norm_num [hh,Fin.sum_univ_succ,primH] at e
  omega

theorem bounds (uq : d.q d.u = W 0 0) {i : L} (hi : i ∈ d.extra) :
    d.v i < 6 ∧ d.z i < 7 ∧ d.h i < 25 ∧ d.beta i ^ 2 ≤ 5 ∧ d.gamma i ^ 2 ≤ 14 := by
  have v := Finset.single_le_sum (f := fun j => d.v j ^ 2) (fun j _ => Nat.zero_le _) hi
  have z := Finset.single_le_sum (f := fun j => d.z j ^ 2) (fun j _ => Nat.zero_le _) hi
  have h := Finset.single_le_sum (f := fun j => d.h j ^ 2) (fun j _ => Nat.zero_le _) hi
  have b := Finset.single_le_sum (f := fun j => d.beta j ^ 2) (fun j _ => sq_nonneg _) hi
  have g := Finset.single_le_sum (f := fun j => d.gamma j ^ 2) (fun j _ => sq_nonneg _) hi
  rw [d.extra_v uq] at v
  rw [d.extra_z uq] at z
  rw [d.extra_h uq] at h
  rw [d.extra_beta uq] at b
  rw [d.extra_gamma uq] at g
  exact ⟨by nlinarith,by nlinarith,by nlinarith,b,g⟩

end Data
end Palcoux
end CatLib.MoritaClassification
