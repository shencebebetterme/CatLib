/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:34:51 +08:00
-/
module

public import CatLib.Classification.RankFive.SmallPath
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree

/-! # The intrinsic field degree of the SU(2) level-nine path

For the last assertion of Palcoux, *Grothendieck rings of complex
fusion categories, rank 5*, §11, Lemma 11.1, p. 21, it suffices
to use the normalized inverse dimension 11 / FPdim. The graph
equations give it an Eisenstein polynomial of degree five. This
does not require a pivot on the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable IntrinsicSphericalization
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SmallGenerator
open Polynomial IntermediateField
open scoped IntermediateField

private def pathPolynomial : ℤ[X] :=
  X^5 + (0 - C 11 * X^4 + C 44 * X^3 - C 77 * X^2 + C 55 * X - C 11)

private theorem path_monic : pathPolynomial.Monic := by
  apply monic_X_pow_add
  compute_degree
  norm_num

private theorem path_degree : pathPolynomial.natDegree = 5 := by
  unfold pathPolynomial
  compute_degree!

private theorem path_irreducible : Irreducible pathPolynomial := by
  let P := Ideal.span ({(11:ℤ)} : Set ℤ)
  have pr : P.IsPrime := (Ideal.span_singleton_prime (by decide : (11:ℤ) ≠ 0)).mpr
    (by norm_num)
  refine irreducible_of_eisenstein_criterion pr ?_ ?_ ?_ ?_ path_monic.isPrimitive
  · simp only [path_monic.leadingCoeff,P,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have lt := coe_lt_degree.mp hn
    rw [path_degree] at lt
    unfold P
    rw [Ideal.mem_span_singleton]
    interval_cases n <;>
      norm_num [pathPolynomial,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  · exact natDegree_pos_iff_degree_pos.mp (by rw [path_degree];decide)
  · unfold P
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [pathPolynomial,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]

private theorem path_finrank {u : ℂ}
    (root : u ^ 5 - 11*u ^ 4 + 44*u ^ 3 - 77*u ^ 2 + 55*u - 11 = 0) :
    Module.finrank ℚ ℚ⟮u⟯ = 5 := by
  let f := pathPolynomial.map (algebraMap ℤ ℚ)
  have irr : Irreducible f :=
    path_monic.irreducible_iff_irreducible_map_fraction_map.mp path_irreducible
  have mon : f.Monic := path_monic.map _
  have a : aeval u f = 0 := by
    simp only [f,pathPolynomial,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_zero,map_sub,map_mul,
      map_pow,map_add,map_zero,aeval_X,aeval_C]
    norm_num
    linear_combination root
  have int : IsIntegral ℚ u := ⟨f,mon,a⟩
  rw [adjoin.finrank int,← minpoly.eq_of_irreducible_of_monic irr a mon]
  exact (pathPolynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))).trans
    path_degree

private theorem path_identity {t y z w D : ℝ}
    (hy : t * t = 1 + y) (hz : t * y = t + z)
    (hw : t * z = y + w) (last : t * w = z + w)
    (sum : D = 1 + y ^ 2 + w ^ 2 + z ^ 2 + t ^ 2) :
    let u := 11 / D
    u ^ 5 - 11*u ^ 4 + 44*u ^ 3 - 77*u ^ 2 + 55*u - 11 = 0 := by
  have nz : D ≠ 0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w,sq_nonneg t]
  have ey : y = t^2 - 1 := by nlinarith
  have ez : z = t^3 - 2*t := by rw [ey] at hz; linarith
  have ew : w = t^4 - 3*t^2 + 1 := by rw [ey,ez] at hw; linarith
  rw [ez,ew] at last
  have norm : 11 / D = 4 - t^2 := by
    apply (div_eq_iff nz).mpr
    rw [sum,ey,ez,ew]
    linear_combination (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1) * last
  dsimp only
  rw [norm]
  linear_combination (-t^5 - t^4 + 4*t^3 + 3*t^2 - 3*t - 1) * last

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "T" => table Model.adjointSU2Level9

/-- The inverse FP dimension generates a quintic field. -/
theorem path_degree_five (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = T) :
    Module.finrank ℚ (dimensionField C) = 5 := by
  let r (i : Fin 5) := fusionFPDim ℂ (e i).rep
  have one : r 0 = 1 := by
    unfold r
    rw [((table_laws Model.adjointSU2Level9).simple_labels ℂ e h).1]
    exact dim_unit
  have row (i : Fin 5) : r 4 * r i = ∑ j, (T 4 i j : ℝ) * r j := by
    rw [← h]
    exact (product (e 4) (e i)).trans (e.sum_comp
      (fun k => (categoryRule ℂ C (e 4) (e i) k : ℝ) * fusionFPDim ℂ k.rep)).symm
  let D := fusionGlobalFPDim (C := C) ℂ
  have poly : let u := 11 / D
              u^5 - 11*u^4 + 44*u^3 - 77*u^2 + 55*u - 11 = 0 := by
    refine path_identity (t := r 4) (y := r 1) (z := r 3) (w := r 2) ?_ ?_ ?_ ?_ ?_
    · simpa [Fin.sum_univ_five,table,entries,one] using row 4
    · simpa [Fin.sum_univ_five,table,entries,one,add_comm] using row 1
    · simpa [Fin.sum_univ_five,table,entries,one] using row 3
    · simpa [Fin.sum_univ_five,table,entries,one,add_comm] using row 2
    · have hd : D = ∑ i, r i ^ 2 := fusionGlobalFPDim_numbering ℂ e
      rw [hd,Fin.sum_univ_five,one,one_pow]
  have f : Module.finrank ℚ ℚ⟮(11 : ℂ) / D⟯ = 5 := by
    apply path_finrank
    exact_mod_cast poly
  have sub : ℚ⟮(11 : ℂ) / D⟯ ≤ dimensionField C :=
    adjoin_simple_le_iff.mpr ((dimensionField C).div_mem (by norm_num)
      globalFPDim_mem_dimensionField)
  let := dimensionField_finite C
  apply le_antisymm
  · exact (dimensionField_degree_le_rank C).trans_eq
      ((Fintype.card_congr e).symm.trans (Fintype.card_fin 5))
  · exact f.symm.trans_le (finrank_le_of_le_right sub)

end SmallGenerator
end CatLib.RankFive
