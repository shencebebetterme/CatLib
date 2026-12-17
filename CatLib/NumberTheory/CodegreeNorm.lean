/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:29:35 +08:00
-/
module

public import CatLib.NumberTheory.DimensionEmbeddings
public import CatLib.NumberTheory.DNumberNecessity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Norm divisibility from integral ratios of codegrees

The product of the ratios of every numerator root to every denominator root
is a rational number. Because each ratio is integral, the product belongs to
the integers, which gives the divisibility of the powers of the constant terms.
-/

@[expose] public section
noncomputable section

namespace CatLib

open Polynomial
open scoped Polynomial

private theorem prod_ratios_integral (u v : Multiset ℂ)
    (h : ∀ x ∈ u, ∀ y ∈ v, IsIntegral ℤ (x/y)) :
    IsIntegral ℤ (u.prod ^ v.card / v.prod ^ u.card) := by
  have row (x : ℂ) (hx : x ∈ u) : IsIntegral ℤ (x ^ v.card / v.prod) := by
    have all := fun y hy => h x hx y hy
    clear h
    induction v using Multiset.induction_on with
    | empty => simpa using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
    | cons y ys ih =>
      rw [Multiset.card_cons,Multiset.prod_cons,pow_succ]
      have eq : x ^ ys.card*x/(y*ys.prod) = (x/y)*(x^ys.card/ys.prod) := by ring
      rw [eq]
      exact (all y (Multiset.mem_cons_self _ _)).mul (ih (fun z hz => all z (Multiset.mem_cons_of_mem hz)))
  clear h
  induction u using Multiset.induction_on with
  | empty => simpa using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
  | cons x xs ih =>
    rw [Multiset.prod_cons,Multiset.card_cons,mul_pow,pow_succ, mul_comm (v.prod ^ xs.card),
      ← div_mul_div_comm]
    exact (row x (Multiset.mem_cons_self _ _)).mul (ih fun z hz => row z (Multiset.mem_cons_of_mem hz))

/-- A rational number `a/b` that is an algebraic integer has `b ∣ a`. -/
theorem dvd_of_integral_div {a b : ℤ} (hb : b ≠ 0) (h : IsIntegral ℤ ((a : ℂ) / b)) :
    b ∣ a := by
  have int : IsIntegral ℤ ((a : ℚ)/b) :=
    (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa using h)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  change (m : ℚ) = (a : ℚ)/b at hm
  have eq := (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mp hm
  exact ⟨m,by exact_mod_cast (eq.symm.trans (mul_comm (m : ℚ) b))⟩

/-- Divisibility in Lemma 12.1 for any pair of monic integral factors.
Repeated roots are counted with multiplicity. -/
theorem codegree_norm_dvd_of_integral_ratios {e f : ℤ[X]} (he : e.Monic) (hf : f.Monic)
    (hn : f.coeff 0 ≠ 0)
    (h : ∀ x : ℂ, aeval x e = 0 → ∀ y : ℂ, aeval y f = 0 → IsIntegral ℤ (x/y)) :
    (f.coeff 0).natAbs ^ e.natDegree ∣ (e.coeff 0).natAbs ^ f.natDegree := by
  classical
  let E := e.map (algebraMap ℤ ℂ)
  let F := f.map (algebraMap ℤ ℂ)
  have root {q : ℤ[X]} (hm : q.Monic) {x : ℂ} (hx : x ∈ (q.map (algebraMap ℤ ℂ)).roots) :
      aeval x q = 0 := by
    simpa [aeval_def,eval₂_eq_eval_map] using (mem_roots (hm.map (algebraMap ℤ ℂ)).ne_zero).mp hx
  have ratio := prod_ratios_integral E.roots F.roots (fun x hx y hy => h x (root he hx) y (root hf hy))
  have ec : E.roots.card = e.natDegree := (IsAlgClosed.splits E).natDegree_eq_card_roots.symm.trans
    (natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _)
  have fc : F.roots.card = f.natDegree := (IsAlgClosed.splits F).natDegree_eq_card_roots.symm.trans
    (natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _)
  have c {q : ℤ[X]} (hm : q.Monic) :
      ((q.coeff 0 : ℤ) : ℂ) = (-1 : ℂ)^q.natDegree * (q.map (algebraMap ℤ ℂ)).roots.prod := by
    have hd : (q.map (algebraMap ℤ ℂ)).natDegree = q.natDegree :=
      natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _
    have hc := (IsAlgClosed.splits (q.map (algebraMap ℤ ℂ))).coeff_zero_eq_prod_roots_of_monic (hm.map _)
    rw [hd] at hc
    simpa using hc
  have eq : ((e.coeff 0 : ℂ)^f.natDegree / (f.coeff 0 : ℂ)^e.natDegree) =
      E.roots.prod^f.natDegree / F.roots.prod^e.natDegree := by
    rw [c he,c hf,mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm e.natDegree f.natDegree]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))
  rw [ec,fc,← eq] at ratio
  have dvd := dvd_of_integral_div (pow_ne_zero e.natDegree hn)
    (a := (e.coeff 0)^f.natDegree) (by simpa using ratio)
  obtain ⟨m,hm⟩ := dvd
  exact ⟨m.natAbs,by simpa [Int.natAbs_mul] using congrArg Int.natAbs hm⟩

/-- The first coefficient divisibility in Ostrik's criterion, expressed in
terms of the absolute values of the norm and trace. -/
theorem trace_norm_dvd_of_integral_ratios {g : ℤ[X]} (mon : g.Monic) (nonzero : g.coeff 0 ≠ 0)
    (ratios : ∀ x : ℂ, aeval x g = 0 → ∀ y : ℂ, aeval y g = 0 → IsIntegral ℤ (x/y)) :
    (g.coeff 0).natAbs ∣ (-g.nextCoeff).natAbs ^ g.natDegree := by
  by_cases zero : g.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero mon zero]
    simp
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨z,eq⟩ := coeff_dvd_of_integral_root_ratios mon nonzero ratios 1 pos
  refine ⟨z.natAbs,?_⟩
  simpa [Int.natAbs_mul, nextCoeff_of_natDegree_pos pos] using congrArg Int.natAbs eq

/-- A complex root of the integral minimal polynomial is reached by a
rational automorphism of the complex numbers. -/
theorem exists_complex_lift_of_minpoly_root {z w : ℂ} (hz : IsIntegral ℤ z)
    (hw : aeval w (minpoly ℤ z) = 0) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = w := by
  let A := algebraicClosure ℚ ℂ
  let p := (minpoly ℤ z).map (algebraMap ℤ ℚ)
  have mon : p.Monic := (minpoly.monic hz).map _
  have irr : Irreducible p :=
    (minpoly.monic hz).irreducible_iff_irreducible_map_fraction_map.mp (minpoly.irreducible hz)
  have r₁ : aeval z p = 0 := by dsimp only [p]; rw [aeval_map_algebraMap]; exact minpoly.aeval ℤ z
  have r₂ : aeval w p = 0 := by dsimp only [p]; rw [aeval_map_algebraMap]; exact hw
  let x : A := ⟨z,mem_algebraicClosure_iff'.mpr ⟨p,mon,r₁⟩⟩
  let y : A := ⟨w,mem_algebraicClosure_iff'.mpr ⟨p,mon,r₂⟩⟩
  have xroot : aeval x p = 0 := Subtype.ext ((aeval_algHom_apply A.val x p).symm.trans r₁)
  have yroot : aeval y p = 0 := Subtype.ext ((aeval_algHom_apply A.val y p).symm.trans r₂)
  have minp : p = minpoly ℚ x := minpoly.eq_of_irreducible_of_monic irr xroot mon
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root'
    (show IsIntegral ℚ x from ⟨p,mon,xroot⟩).isAlgebraic (minp ▸ yroot)
  obtain ⟨σ,hσ⟩ := RankThree.extend_algebraicNumbers_aut g.toRingEquiv
  exact ⟨σ.toRatAlgEquiv,(hσ x).trans (congrArg Subtype.val hg)⟩

end CatLib
