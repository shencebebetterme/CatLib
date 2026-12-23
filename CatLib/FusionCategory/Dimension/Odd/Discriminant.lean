/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:52:16 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Orbit
public import CatLib.NumberTheory.QuadraticOrbit

/-! # A divisor obstruction for isolated dual pairs -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

open FusionCenter.Restriction ModularDimension
open scoped ComplexConjugate
attribute [local instance] BraidedFusionCategory.ofExisting
namespace Data
variable (D : Data C) [Fintype (SimpleClass (Center C))]

open QuadraticOrbit
variable {b : SimpleClass (Center C)} {f : ℕ}

theorem gap_sum (ne : b ≠ v) (h : D.mass = D.center.d b * f) :
    ∑ i : I, gap ((f : ℂ) * D.row b i) = 2 * vacuum b * (f : ℂ)^3 := by
  have z : ∑ i : I, D.row b i * D.row b i = 0 :=
    (D.row_product b b).trans (ite_eq_right (D.center.nonselfdual b ne))
  have w := congrArg (starRingEnd ℂ) z
  simp only [map_sum,map_mul,map_zero] at w
  calc
    _ = (f : ℂ)^2 * (2 * (∑ i : I, D.row b i * conj (D.row b i)) -
        (∑ i : I, D.row b i * D.row b i) -
        ∑ i : I, conj (D.row b i) * conj (D.row b i)) := by
      rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [gap,map_mul,map_natCast]
      ring
    _ = _ := by rw [z,w,D.row_norm b h]; ring

/-- When a dual pair is the only pair with its dimension and multiplicity,
the squared differences of scaled restricted rows detect an imaginary
quadratic discriminant. The odd squarefree part divides the
product of the vacuum multiplicity and formal codegree. -/
theorem discriminant_divisor (ne : b ≠ v) (h : D.mass = D.center.d b * f)
    (mult : ¬ 4 ∣ vacuum b)
    (only : ∀ c : L, D.center.d c = D.center.d b → vacuum c = vacuum b →
      c = b ∨ c = fusionDualClass ℂ b) :
    ∃ d : ℕ, Squarefree d ∧ d % 4 = 3 ∧ d ∣ vacuum b * f := by
  let z (i : I) := (f : ℂ) * D.row b i
  have dual (i : I) : z (fusionDualClass ℂ i) = conj (z i) := by
    simp only [z,D.dual_row,map_mul,map_natCast]
  have orb (σ : ℂ ≃ₐ[ℚ] ℂ) :
      (∀ i, σ (z i) = z i ∧ σ (conj (z i)) = conj (z i)) ∨
      (∀ i, σ (z i) = conj (z i) ∧ σ (conj (z i)) = z i) := by
    obtain ⟨c,dc,vc,a⟩ := D.row_galois b σ
    rcases only c dc vc with rfl|rfl
    · left
      intro i
      rw [← dual]
      simp only [z,map_mul,map_natCast,a,and_self]
    · right
      intro i
      rw [← dual]
      simp only [z,map_mul,map_natCast,a,D.row_dual]
      simp only [D.dual_row,Complex.conj_conj,and_self]
  obtain ⟨a,eq,modulus,prod⟩ := discriminant z (D.row_integral b h) orb
  have sum : ∑ i ∈ pairs C, a i = vacuum b * f^3 := by
    have l : ∑ i, a i = 2 * vacuum b * f^3 := by
      have e : ((∑ i, a i : ℕ) : ℂ) = 2 * vacuum b * (f : ℂ)^3 := by
        simp only [Nat.cast_sum,eq]
        exact D.gap_sum ne h
      exact_mod_cast e
    have v0 : a (u) = 0 := by
      apply Nat.cast_injective (R:=ℂ)
      rw [eq,gap,← dual,dual_unit,sub_self]
      norm_num
    rw [D.pair_sum a,v0] at l
    · nlinarith
    intro i
    apply Nat.cast_injective (R:=ℂ)
    rw [eq,eq,dual,gap,gap,Complex.conj_conj]
    ring
  have ofd : Odd f := (Nat.odd_mul.mp (h ▸ D.odd : Odd (D.center.d b * f))).2
  have nod : ¬ 4 ∣ ∑ i ∈ pairs C, a i := by
    rw [sum]
    have cop := (Nat.coprime_two_right.mpr (ofd.pow : Odd (f^3))).symm.pow_left 2
    exact fun dv => mult (cop.dvd_of_dvd_mul_right dv)
  obtain ⟨d,sd,md,dv⟩ := common _ a modulus prod nod
  rw [sum] at dv
  refine ⟨d,sd,md,(sd.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp ?_⟩
  rw [mul_pow]
  exact dv.trans (mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0)) dvd_rfl)

theorem codegree_divisor (ne : b ≠ v) (h : D.mass = D.center.d b * f)
    (small : vacuum b = 1 ∨ vacuum b = 2)
    (only : ∀ c : L, D.center.d c = D.center.d b → vacuum c = vacuum b →
      c = b ∨ c = fusionDualClass ℂ b) :
    ∃ d : ℕ, Squarefree d ∧ d % 4 = 3 ∧ d ∣ f := by
  obtain ⟨d,sd,md,dv⟩ := D.discriminant_divisor ne h (by omega) only
  refine ⟨d,sd,md,?_⟩
  rcases small with s|s
  · rwa [s,one_mul] at dv
  rw [s] at dv
  have cop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)
  exact cop.dvd_of_dvd_mul_left dv

end Data
end CatLib.OddDimension
