/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Galois
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.TraceValues

/-! # Two rational traces of the inverse twist

Average over eight automorphisms of the sixtieth roots, once directly
and once with the quadratic character modulo five. The power-basis
identities hold on all 29 labels, including those of order four.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Modular

open scoped Classical goldenRatio
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- Twist classes with a common rational and quadratic trace. -/
def band (i : Label) : Fin 6 :=
  if i < 5 then 0 else if i < 9 then 5 else if i < 11 then 0 else
  if i < 15 then 1 else if i < 19 then 2 else if i < 21 then 3 else 4

namespace Datum
open Traces

private def ex : Fin 8 → ℕ := ![1,59,19,41,17,43,7,53]
private def chi : Fin 8 → ℤ := ![1,1,1,1,-1,-1,-1,-1]

private def angle (i : Label) (j : Fin 8) : Fin 60 :=
  ⟨(ex j * twistExponent i) % 60,Nat.mod_lt _ (by decide)⟩

private def plain : Fin 6 → ℤ := ![8,-2,-2,-4,1,0]
private def signed : Fin 6 → ℤ := ![0,2,-2,0,-1,0]

private theorem tables : ∀ (i : Label) (b : Fin 16),
    (∑ j, powers (angle i j) b) = plain (band i) * powers 0 b ∧
    (∑ j, chi j * powers (angle i j) b) = signed (band i) *
      (powers 0 b + 2 * powers 12 b + 2 * powers 48 b) := by
  decide +kernel

variable (a : Datum)

private theorem weights (i : Label) :
    (∑ j, a.z ^ (angle i j).val) = (plain (band i) : ℂ) ∧
    (∑ j, (chi j : ℂ) * a.z ^ (angle i j).val) =
      signed (band i) * (2 * (φ : ℂ) - 1) := by
  have f (b : Fin 16) := congrArg (Int.cast (R := ℂ)) (tables i b).1
  have g (b : Fin 16) := congrArg (Int.cast (R := ℂ)) (tables i b).2
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at f g
  constructor
  · calc
      _ = (plain (band i) : ℂ) * eval a.z (powers 0) := by
        simp_rw [← eval_pow a.prim (angle i _)]
        unfold eval
        rw [Finset.sum_comm,Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul,f,mul_assoc]
      _ = _ := by rw [eval_pow a.prim];norm_num
  calc
    _ = (signed (band i) : ℂ) *
        (eval a.z (powers 0) + 2 * eval a.z (powers 12) + 2 * eval a.z (powers 48)) := by
      simp_rw [← eval_pow a.prim (angle i _)]
      unfold eval
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [← mul_assoc,← Finset.sum_mul,g]
      ring
    _ = _ := by simp only [eval_pow a.prim,a.emb];congr 1;norm_num;ring

private theorem samples : ∃ σ : Fin 8 → (ℂ ≃ₐ[ℚ] ℂ),
    ∀ j i, σ j ((a.t i)⁻¹) = a.z ^ (angle i j).val := by
  have cop : ∀ j, Nat.Coprime 60 (60 - ex j) := by decide
  have bd : ∀ j, ex j ≤ 60 := by decide
  choose σ q using fun j => CyclotomicProjection.power_automorphism (by decide) (cop j)
  refine ⟨σ,fun j i => ?_⟩
  rw [t,map_inv₀,map_pow,q j a.z a.prim.pow_eq_one]
  apply inv_eq_of_mul_eq_one_right
  unfold angle
  rw [← a.reduce_pow (ex j * twistExponent i),pow_mul,← mul_pow,← pow_add,
    Nat.sub_add_cancel (bd j),a.prim.pow_eq_one,one_pow]


/-- The untwisted and quadratic traces, for any rational vector. -/
theorem traces (v : Vector) (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, σ (v i) = v i)
    (u : ℂ) (fixedu : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ u = u)
    (h : ∑ i, (a.t i)⁻¹ * v i = u * (2 * (φ : ℂ) - 1)) :
    (∑ i, ![8,-2,-2,-4,1,0] (band i) * v i = (0 : ℂ)) ∧
    (∑ i, ![0,2,-2,0,-1,0] (band i) * v i = 8 * u) := by
  obtain ⟨σ,q⟩ := a.samples
  have sq : 2 * (φ : ℂ) - 1 = 1 + 2 * (a.t 11)⁻¹ + 2 * (a.t 13)⁻¹ := by
    have hi : (a.z ^ 12)⁻¹ = a.z ^ 48 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add];exact a.prim.pow_eq_one
    have hj : (a.z ^ 48)⁻¹ = a.z ^ 12 := by rw [← hi,inv_inv]
    change 2 * (φ : ℂ) - 1 = 1 + 2 * (a.z ^ 12)⁻¹ + 2 * (a.z ^ 48)⁻¹
    rw [hi,hj,a.emb];ring
  have point (j : Fin 8) : ∑ i, a.z ^ (angle i j).val * v i =
      u * (1 + 2 * a.z ^ (angle 11 j).val + 2 * a.z ^ (angle 13 j).val) := by
    have e := congrArg (σ j) h
    rw [sq] at e
    simpa only [map_sum,map_mul,map_add,map_one,map_ofNat,fixedu,fixed,q] using e
  have avg (c : Fin 8 → ℂ) :
      ∑ i, (∑ j, c j * a.z ^ (angle i j).val) * v i =
        u * ((∑ j, c j) + 2 * (∑ j, c j * a.z ^ (angle 11 j).val) +
          2 * (∑ j, c j * a.z ^ (angle 13 j).val)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc,← Finset.mul_sum,point]
    ring
  constructor
  · have cast (k : Fin 6) : (plain k : ℂ) = ![8,-2,-2,-4,1,0] k := by
      fin_cases k <;> norm_num [plain]
    have p := avg (fun _ => 1)
    simp only [one_mul,fun i => (a.weights i).1,cast] at p
    rw [p]
    norm_num [band]
  have cast (k : Fin 6) : (signed k : ℂ) = ![0,2,-2,0,-1,0] k := by
    fin_cases k <;> norm_num [signed]
  have e := avg (fun j => (chi j : ℂ))
  have z : ∑ j, (chi j : ℂ) = 0 := by norm_num [Fin.sum_univ_succ,chi]
  simp only [z,fun i => (a.weights i).2,cast] at e
  have nz : 2 * (φ : ℂ) - 1 ≠ 0 := by
    have fe : (φ : ℂ)^2 = φ+1 := by exact_mod_cast Real.goldenRatio_sq
    have se : (2 * (φ : ℂ) - 1)^2 = 5 := by linear_combination 4 * fe
    intro n
    rw [n] at se
    norm_num at se
  apply mul_left_cancel₀ nz
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc (2 * (φ : ℂ) - 1),mul_comm (2 * (φ : ℂ) - 1)]
  rw [e]
  norm_num [band]
  ring

end Datum
end CatLib.MoritaClassification.Modular
