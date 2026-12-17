/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RegularColumns
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Exchange
public import CatLib.FusionRing.FibonacciAction.Braid

/-! # Left and right regular matchings

Duality turns left multiplication into right multiplication. Associativity gives
commuting matchings and the change-of-descent condition needed for exchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Biregular

open CategoryTheory MonoidalCategory Finset
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B : Matrix ι ι ℤ} (h : IsFibonacciAction A) (g : IsFibonacciAction B)

include h g in
/-- Across a right edge, a left ascent can become a left descent only
when the two edges coincide. -/
theorem change_of_descent (comm : A * B = B * A) (i : ι)
    (a : A i i = 0) (b : A (g.partner i) (g.partner i) = 1) :
    h.partner i = g.partner i := by
  by_contra ne
  have q := congrArg (fun m : Matrix ι ι ℤ => m i (g.partner i)) comm
  have ne' : h.partner i ≠ g.partner (g.partner i) := by rw [g.involutive i]; exact h.partner_ne _
  rw [h.mul_apply,g.mul_apply,a,b,h.zero (g.partner_ne i) (Ne.symm ne),
    g.symm (h.partner i) _,g.zero ne ne'] at q
  omega

include h in
theorem entries (H : ι → ℕ)
    (loop : ∀ i, A i i = 0 → H (h.partner i) = H i + 1) (i j : ι) :
    A i j = (if h.partner i = j then 1 else 0) +
      (if H (h.partner i) < H i ∧ i = j then 1 else 0) := by
  by_cases a : i = j
  · subst j
    rw [ite_eq_right (h.partner_ne _),zero_add]
    rcases h.diag i with z|z
    · rw [loop i z,ite_eq_right (by omega),z]
    have top := loop (h.partner i) (by have := h.one_loop i; omega)
    rw [h.involutive i] at top
    rw [ite_eq_left ⟨by omega,rfl⟩,z]
  rw [ite_eq_right (show ¬(_ ∧ i = j) from fun e => a e.2),add_zero]
  split
  · next eq => rw [← eq,h.edge]
  · next eq => exact h.zero (Ne.symm a) (Ne.symm eq)

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "u₀" => fusionUnitClass (C := C) ℂ
local notation "F" => simpleFusionMatrix (C := C) ℂ
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "I" => SimpleClass C

theorem dual_unit : δ u₀ = u₀ := by
  apply (simpleFusionMatrix_linearIndependent ℂ).injective
  rw [simpleFusionMatrix_dual,simpleFusionMatrix_unit,Matrix.transpose_one]

omit [Fintype (SimpleClass C)] in
theorem dual_dim (i : I) : fusionFPDim ℂ (δ i).rep = fusionFPDim ℂ i.rep := by
  let e := @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual ℂ i.rep)
  exact (fusionFPDim_iso ℂ e).trans (fusionFPDim_dual_rep ℂ i)

theorem dual_eq {i : I} (a : IsFibonacciAction (F i)) : δ i = i := by
  apply (simpleFusionMatrix_linearIndependent ℂ).injective
  rw [simpleFusionMatrix_dual]
  exact Matrix.ext (fun x y => a.symm y x)

def right (b : I) : Matrix I I ℤ := Matrix.of fun i j => F b (δ i) (δ j)

theorem right_apply (b i j : I) : right b i j = F i j b := by
  have pair (k l : I) : F k u₀ l = if k = δ l then 1 else 0 :=
    fusionMultiplicity_unit ℂ k l
  have q := congrArg (fun m : Matrix I I ℤ => m u₀ (δ j)) (simpleFusionMatrix_mul ℂ i b)
  rw [Matrix.mul_apply] at q
  have e (x : I) : i = δ x ↔ δ i = x :=
    ⟨fun h => by rw [h,fusionDualClass_involutive ℂ _],
     fun h => by rw [← h,fusionDualClass_involutive ℂ _]⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,pair,e,fusionDualClass_involutive ℂ _,
    smul_eq_mul,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,sum_ite_eq,
    sum_ite_eq',mem_univ,ite_true] at q
  exact q

theorem commute (a b : I) (fb : IsFibonacciAction (F b)) : F a * right b = right b * F a := by
  have e (i j : I) : right b i j = F j i b := (fb.symm (δ i) (δ j)).trans (right_apply b j i)
  ext i j
  have q := congrArg (fun m : Matrix I I ℤ => m i b) (simpleFusionMatrix_mul ℂ a j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul] at q
  simp only [Matrix.mul_apply,e]
  exact q.trans (sum_congr rfl fun k _ => mul_comm _ _)

variable {b : SimpleClass C} (fb : IsFibonacciAction (simpleFusionMatrix ℂ b))
include fb

theorem fib_right : IsFibonacciAction (right b) := by
  refine ⟨fun i j => fb.nonneg _ _,fun i j => fb.symm _ _,?_⟩
  ext i j
  let d := (fusionDualClass_involutive (C := C) ℂ).toPerm _
  have q := congrArg (fun m : Matrix I I ℤ => m (d i) (d j)) fb.quadratic
  rw [Matrix.mul_apply,← Equiv.sum_comp d,Matrix.add_apply,Matrix.one_apply,d.injective.eq_iff] at q
  rw [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply]
  exact q

theorem right_neighbor (i : I) : (fib_right fb).partner i = δ (fb.partner (δ i)) := by
  have p := (fib_right fb).edge i
  change F b (δ i) (δ ((fib_right fb).partner i)) = 1 at p
  rcases fb.support (show F b (δ i) (δ ((fib_right fb).partner i)) ≠ 0 by omega) with z|z
  · exact ((fib_right fb).partner_ne i ((fusionDualClass_involutive ℂ).injective z)).elim
  rw [← z,fusionDualClass_involutive ℂ _]

theorem left_unit : fb.partner u₀ = b := by
  have q := fb.edge u₀
  rw [fb.symm,simpleFusionMatrix_unitColumn] at q
  split at q
  · assumption
  · contradiction

theorem product_partner (i k : I) (e : F b * F i = F k) : fb.partner i = k := by
  have q := congrArg (fun m : Matrix I I ℤ => m (fb.partner i) u₀) e
  rw [Matrix.mul_apply] at q
  simp only [simpleFusionMatrix_unitColumn,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true,fb.symm (fb.partner i) i,fb.edge] at q
  split at q
  · assumption
  · contradiction

end CatLib.MoritaClassification.Biregular
