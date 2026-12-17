/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Fejer

/-! # The multiplicities of both quadratic pairs

Verlinde's formula at the scale-five column gives an integer and
a radical equation. The latter, with the original Gram relation,
gives equality of the two counts in each quadratic pair.
-/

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

namespace K

def va : Kind → ℤ := ![1080,1080,0,270,320,0,-45,-45,5,5,0,0,0,-80,-405,-405,-1080,4320]
def vb : Kind → ℤ := ![480,-480,0,0,0,0,-15,15,5,-5,0,0,0,0,-135,135,540,-1920]
theorem pair (k : Kind) :
    va k * x k + 5 * vb k * y k = 120 * c k^3 ∧ va k * y k + vb k * x k = 0 := by
  revert k
  decide +kernel

end K

theorem radical (a b c e : ℤ) (h : (a : ℂ) + b * (2*(φ : ℂ)-1) =
    c + e * (2*(φ : ℂ)-1)) : a = c ∧ b = e := by
  have eq : ((a-b : ℤ) : ℂ) + ((2*b : ℤ) : ℂ) * (φ : ℂ) =
      ((c-e : ℤ) : ℂ) + ((2*e : ℤ) : ℂ) * (φ : ℂ) := by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    linear_combination h
  have v : ((a-b : ℤ) : ℝ) + ((2*b : ℤ) : ℝ) * φ =
      ((c-e : ℤ) : ℝ) + ((2*e : ℤ) : ℝ) * φ := by exact_mod_cast eq
  obtain ⟨l,r⟩ := GoldenRatio.coeff v
  omega

namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

theorem reciprocal_gamma (i : L) :
    2 * (d.gamma i : ℂ)^3 / d.q i =
    K.va (d.kind i) + K.vb (d.kind i) * (2*(φ : ℂ)-1) := by
  rw [div_eq_iff (d.nz _),d.kc]
  let j := d.kind i
  have a : (K.va j : ℂ) * K.x j + 5 * K.vb j * (K.y j : ℂ) = 120 * (K.c j : ℂ)^3 :=
    by exact_mod_cast (K.pair j).1
  have b : (K.va j : ℂ) * K.y j + K.vb j * (K.x j : ℂ) = 0 :=
    by exact_mod_cast (K.pair j).2
  have v := d.q_eq i
  rw [d.kx,d.ky] at v
  have w : (2*(φ : ℂ)-1)^2 = 5 := by linear_combination 4 * phi_sq
  change 2 * (K.c j : ℂ)^3 = (K.va j + K.vb j * (2*(φ : ℂ)-1)) * d.q i
  change 60 * d.q i = K.x j + K.y j * (2*(φ : ℂ)-1) at v
  linear_combination - a / 60 - (2*(φ : ℂ)-1) / 60 * b -
    ((K.va j : ℂ) + K.vb j * (2*(φ : ℂ)-1)) / 60 * v - (K.y j : ℂ) * K.vb j / 60 * w

theorem cubic : ∃ n : ℕ,
    (∑ i, K.va (d.kind i)) = 250 * (n : ℤ) ∧ (∑ i, K.vb (d.kind i)) = 0 := by
  obtain ⟨n,h⟩ := d.verlinde (d.pick 3)
  refine ⟨n,radical _ _ _ _ ?_⟩
  simp only [Int.cast_zero,zero_mul,add_zero,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,← h,
    Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← d.reciprocal_gamma,d.symm (d.pick 3)]
  have v : d.S i (d.pick 3) = (d.gamma i : ℂ) / 5 :=
    (eq_div_iff (by norm_num : (5 : ℂ) ≠ 0)).mpr ((mul_comm ..).trans (d.col3 _))
  rw [v,map_div₀,map_intCast,map_ofNat]
  ring

theorem counts : d.count 6 = 3 ∧ d.count 7 = 3 ∧ d.count 8 = 2 ∧ d.count 9 = 2 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  obtain ⟨f,g,h,i,j,k⟩ := d.empty_counts
  obtain ⟨n,u,v⟩ := d.cubic
  rw [d.fiber_sum] at u
  rw [d.fiber_sum] at v
  norm_num [Fin.sum_univ_succ,K.va,K.vb,a,b,c,e,f,g,h,i,j,k,d.y_count,nsmul_eq_mul] at u v
  have t := d.gamma_count
  have z := d.gamma_v
  omega

theorem last_count : d.count 10 + 9 * d.count 11 = 10 := by
  obtain ⟨a,b,c,e⟩ := d.primary_count
  obtain ⟨f,g,h,i,j,k⟩ := d.empty_counts
  obtain ⟨u,v,w,x⟩ := d.counts
  have s := (d.fiber_sum (fun k => K.v k^2)).symm
  simp only [← d.kv,Data.v,sq,d.gram] at s
  norm_num [Fin.sum_univ_succ,K.v,G,a,b,c,e,f,g,h,i,j,k,d.y_count,d.imaginary_count,u,v,w,x,
    nsmul_eq_mul] at s
  omega

end Modal
end Palcoux
end CatLib.MoritaClassification
