/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:13:20 +08:00
-/
module

public import CatLib.Modular.PrimeDimension.Shift
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Gauss sums when the normalized vacuum twist is trivial -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree

open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {I : Type*} [Fintype I] {p : ℕ}


namespace PrimeData
variable (D : PrimeData I p) [Fact (5 ≤ p)]

variable (hu : D.normalized D.u = 1)
include hu

theorem unshifted (σ : ℂ ≃ₐ[ℚ] ℂ) (i : I) :
    σ (σ (D.t i)) = D.t (D.perm σ i) := by
  have a : D.t (D.perm σ D.u) = 1 := (D.twist_eq (j := D.u)
    (by rw [D.normalized_perm,hu,map_one,map_one])).trans D.u_twist
  simpa [a] using D.twist_action σ i

def higher (n : ℕ) := ∑ i, (D.w i : ℂ) * D.t i ^ n

theorem higher_apply (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : ∀ i, σ (D.t i) = D.t i ^ n) :
    σ (D.higher n) = D.gaussSum := by
  unfold higher gaussSum
  simp only [map_sum,map_mul,D.weight_perm]
  rw [← Equiv.sum_comp (D.perm σ) (fun i => (D.w i:ℂ) * D.t i)]
  exact Finset.sum_congr rfl fun i _ => by rw [← h,D.unshifted hu]

theorem gauss_square : D.gaussSum^2 = p ∨ D.gaussSum^2 = -(p:ℂ) := by
  have c : (D.c^6)^4 = 1 := by
    rw [normalized,D.u_twist,one_div,inv_pow,inv_eq_one] at hu
    rw [← pow_mul]
    exact hu
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder
    (D.coprime.of_dvd_right (by decide : 4 ∣ 24)) 1 3
  have ca : (p*4).Coprime a :=
    (Nat.Coprime.mul_right (ha.gcd_eq.trans (by simp)) (hb.gcd_eq.trans (by decide))).symm
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos D.prime.pos
    (by decide : 0 < 4)) ca
  have b := D.higher_apply hu 1 σ (fun i => by
    rw [hσ _ (by rw [pow_mul,D.twist_p,one_pow]),pow_eq_pow_of_modEq ha (D.twist_p i)])
  have f : σ D.gaussSum = D.gaussSum := by simpa [higher,gaussSum] using b
  have g : D.gaussSum^2 = p * D.c^6 := D.gauss
  have e := congrArg σ g
  rw [map_pow,f,g,map_mul,map_natCast,hσ (D.c^6)
    (by rw [Nat.mul_comm,pow_mul,c,one_pow]),pow_eq_pow_of_modEq hb c] at e
  have pn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.prime.ne_zero
  have a' := mul_left_cancel₀ pn e
  have sq : (D.c^6)^2 = 1^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 D.c_ne)
    rw [one_pow,mul_one,← pow_succ',a'.symm]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with h|h
  · exact .inl (by rw [g,h,mul_one])
  · exact .inr (by rw [g,h,mul_neg_one])

theorem gauss_sign (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ D.gaussSum = D.gaussSum ∨ σ D.gaussSum = -D.gaussSum := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow]
  rcases D.gauss_square hu with a|a <;> simp [a]

theorem gauss_negative : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ D.gaussSum = -D.gaussSum := by
  by_contra! bad
  have int : IsIntegral ℤ D.gaussSum := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rcases D.gauss_square hu with a|a
    · rw [a]; exact isIntegral_natCast p
    · rw [a]; exact (isIntegral_natCast p).neg
  obtain ⟨z,hz⟩ := integer_of_fixed_complex int fun σ => (D.gauss_sign hu σ).resolve_right (bad σ)
  have sq : z^2 = (p:ℤ) ∨ z^2 = -(p:ℤ) := by
    have e := D.gauss_square hu
    rw [← hz] at e
    exact_mod_cast e
  apply D.prime.prime.not_isSquare
  refine ⟨z.natAbs,?_⟩
  rw [← pow_two,← Int.natAbs_pow]
  rcases sq with e|e <;> simp [e]

theorem higher_sign {n : ℕ} (hn : n ∈ (Finset.range p).erase 0) :
    D.higher n = D.gaussSum ∨ D.higher n = -D.gaussSum := by
  obtain ⟨ne,lt⟩ := Finset.mem_erase.mp hn
  have cop := D.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (Finset.mem_range.mp lt))
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism D.prime.pos cop
  have e := D.higher_apply hu n σ fun i => hσ _ (D.twist_p i)
  rw [show D.higher n = σ.symm D.gaussSum by rw [← e,σ.symm_apply_apply]]
  exact D.gauss_sign hu _

omit hu in
theorem fourier_zero :
    ∑ n ∈ Finset.range p, D.higher n =
      (p:ℂ) * ∑ i, if D.t i = 1 then (D.w i:ℂ) else 0 := by
  unfold higher
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  split_ifs with h
  · simp [h,mul_comm]
  · rw [geom_sum_eq h,D.twist_p];simp

theorem vacuum_mass : (∑ i, if D.t i = 1 then (D.w i:ℂ) else 0) = 1 := by
  obtain ⟨σ,hσ⟩ := D.gauss_negative hu
  have fix (i : I) : D.t (D.perm σ i) = 1 ↔ D.t i = 1 := by
    rw [← D.unshifted hu,map_eq_one_iff σ σ.injective,map_eq_one_iff σ σ.injective]
  let x := ∑ i, if D.t i = 1 then (D.w i:ℂ) else 0
  have f : σ x = x := by
    unfold x
    rw [map_sum,← Equiv.sum_comp (D.perm σ) (fun i => if D.t i = 1 then (D.w i:ℂ) else 0)]
    exact Finset.sum_congr rfl fun i _ => by simp [fix,apply_ite σ,D.weight_perm]
  let s := (Finset.range p).erase 0
  have neg : σ (∑ n ∈ s, D.higher n) = -∑ n ∈ s, D.higher n := by
    rw [map_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rcases D.higher_sign hu hn with h|h <;> simp [h,hσ]
  have z : D.higher 0 = p := by simpa [higher] using congrArg Complex.ofReal D.total
  have e : ∑ n ∈ s, D.higher n + (p:ℂ) = p*x := by
    rw [← D.fourier_zero,← Finset.sum_erase_add _ D.higher (Finset.mem_range.mpr D.prime.pos),z]
  have g := congrArg σ e
  rw [map_add,neg,map_natCast,map_mul,map_natCast,f] at g
  change x = 1
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr D.prime.ne_zero : (p:ℂ) ≠ 0)
  linear_combination -(e+g)/2

theorem vacuum_only (i : I) (hi : D.t i = 1) : i = D.u := by
  let w := fun j => if D.t j = 1 then D.w j else 0
  have mass : ∑ j, w j = 1 := by
    apply Complex.ofReal_injective
    simpa [w,apply_ite Complex.ofReal] using D.vacuum_mass hu
  have unit : w D.u = 1 := by simp [w,D.u_twist,D.u_weight]
  by_contra ne
  have a : 0 < ∑ j ∈ Finset.univ.erase D.u, w j := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,by simp [ne],by simp [w,hi,D.weight]⟩
    unfold w
    split
    · exact (D.weight j).le
    · exact le_rfl
  have h := Finset.sum_erase_add Finset.univ w (Finset.mem_univ D.u)
  linarith

theorem fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : D.perm σ D.u = D.u :=
  D.vacuum_only hu _ (by rw [← D.unshifted hu,D.u_twist,map_one,map_one])

end PrimeData

end CatLib.Codegree
