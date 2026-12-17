/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:15:38 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Five
public import CatLib.Modular.WZW.TypeE8Roots

/-! # Ratios of E₈ quantum dimensions

Checking a permutation of the root exponents certifies the cancellation
of the common factors in two Weyl products. The difference of the sums
of the uncancelled exponents determines the remaining power of q.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Five
open DynkinType CyclotomicCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable (T : Five) {k : ℕ}
local instance : Fintype E₈.PositiveRoot := E₈.positiveRootFintype

private theorem sq (k : ℕ) : (E₈.q k : ℂ)^2 = v k := by
  change Complex.exp (Real.pi * Complex.I / ↑(E₈.lacing * (k + E₈.dualCoxeter))) ^ 2 = _
  rw [show E₈.lacing = 1 by decide,one_mul,pow_two,← Complex.exp_add,← two_mul,
    ← mul_div_assoc,← mul_assoc]
  rfl

private def product (k : ℕ) (ns : List ℕ) : ℂ :=
  (ns.map fun n => (E₈.q k : ℂ)^n - ((E₈.q k : ℂ)^n)⁻¹).prod

private theorem factor (k : ℕ) (ns : List ℕ) :
    (E₈.q k : ℂ)^ns.sum * product k ns = factors (v k) ns := by
  induction ns with
  | nil => simp [product,factors]
  | cons n ns ih =>
    have eq : (E₈.q k : ℂ)^n * ((E₈.q k : ℂ)^n - ((E₈.q k : ℂ)^n)⁻¹) = v k ^ n - 1 := by
      rw [mul_sub,mul_inv_cancel₀ (pow_ne_zero _ (E₈.q k).ne_zero),← pow_two,← sq,pow_right_comm]
    rw [List.sum_cons,pow_add]
    change _ * (((E₈.q k : ℂ)^n - ((E₈.q k : ℂ)^n)⁻¹) * product k ns) = (v k ^ n - 1) * factors (v k) ns
    rw [mul_mul_mul_comm,eq,ih]

private theorem append (k : ℕ) (xs ys : List ℕ) :
    product k (xs ++ ys) = product k xs * product k ys := by
  simp [product]

private theorem roots_product (h : T.Valid) (i : Fin 5) (a : Weight E₈ k)
    (ha : a.val = T.target i) :
    product k (T.roots i) =
      (a.qdim : ℂ) * ∏ j, (Weight.vacuum E₈ k).quantumFactor j := by
  rw [← a.quantumProduct_eq_qdim,div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr
    fun j _ => (Weight.vacuum E₈ k).quantumFactor_ne_zero j)]
  obtain ⟨e,he⟩ := positiveRoots
  rw [product,roots,List.map_ofFn,List.prod_ofFn,← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro j _
  rw [Weight.quantumFactor,he,ha,zpow_neg,← Int.toNat_of_nonneg (h.small i j).1,zpow_natCast]
  rfl

theorem ratio (h : T.Valid) (a b : Weight E₈ k)
    (ha : a.val = T.target 3) (hb : b.val = T.target 4) :
    (a.qdim : ℂ) * (v k ^ T.extra * factors (v k) T.den) =
      (b.qdim : ℂ) * factors (v k) T.num := by
  have eq : product k (T.roots 3 ++ T.den) = product k (T.roots 4 ++ T.num) :=
    (h.perm.map _).prod_eq
  rw [append,append,T.roots_product h 3 a ha,T.roots_product h 4 b hb,
    mul_right_comm,mul_right_comm (b.qdim : ℂ)] at eq
  have hd := mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr
    fun j _ => (Weight.vacuum E₈ k).quantumFactor_ne_zero j) eq
  rw [← factor,← factor,h.balance,pow_add,pow_mul,sq]
  linear_combination ((E₈.q k : ℂ)^T.den.sum * (v k)^T.extra) * hd

end CatLib.WZW.TypeE8.Five
