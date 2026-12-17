/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:07:03 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicTrace
public import CatLib.Classification.RankFour.QuarticField
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # The square discriminant of the rational-plus-cyclic-cubic character table -/
@[expose] public section
noncomputable section
open CategoryTheory CatLib.SelfDualSphericalization IntermediateField Matrix Polynomial
open scoped IntermediateField Classical Matrix
namespace CatLib.RankFour

private theorem rational_of_square_in_cubic (K : IntermediateField ℚ ℂ) (deg : Module.finrank ℚ K=3)
    {x : ℂ} (mem : x ∈ K) {a : ℚ} (sq : x^2=(a:ℂ)) : ∃ y : ℚ, (y:ℂ)=x := by
  let L := ℚ⟮x⟯
  have incl : L≤K := adjoin_simple_le_iff.mpr mem
  let p : ℚ[X] := X^2-C a
  have mon : p.Monic := monic_X_pow_sub_C _ (by decide)
  have ev : aeval x p=0 := by simp [p,sq]
  have alg : IsIntegral ℚ x := ⟨p,mon,ev⟩
  have small : Module.finrank ℚ L≤2 := by
    rw [show L=ℚ⟮x⟯ from rfl,adjoin.finrank alg]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ x ev) mon.ne_zero).trans (by dsimp [p];compute_degree)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  have div := finrank_dvd_of_le_right incl
  rw [deg] at div
  have one : Module.finrank ℚ L=1 :=
    ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ div).resolve_right (by omega)
  have lo : ¬2≤(minpoly ℚ x).natDegree := by rw [←adjoin.finrank alg]; change ¬2≤Module.finrank ℚ L;omega
  by_contra hn
  exact lo ((minpoly.two_le_natDegree_iff alg).mpr hn)

namespace Parameters
variable {P : Parameters} {d : Fin 4 → ℂ}

/-- Character entries of a rank-four integral table are algebraic integers. -/
theorem IsCharacter.integral (h : P.IsCharacter d) (i : Fin 4) : IsIntegral ℤ (d i) := by
  let : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a=b)
  let M := Matrix.of (P.tensor i)
  refine ⟨M.charpoly,Matrix.charpoly_monic _,?_⟩
  rw [←Polynomial.aeval_def]
  apply (PositiveBasis.spectrum_integer_matrix M (d i)).mp
  apply (mem_spectrum_iff_mulVec_eigen _ _).mpr
  refine ⟨d,fun z => one_ne_zero (h.1.symm.trans (congrFun z 0)),funext fun j => ?_⟩
  exact (h.2 i j).symm

/-- The square of the character determinant is the product of all four
formal codegrees. In a Galois cubic field the determinant is rational and
integral, so this product is a square in the ordinary integers. -/
theorem CubicFrame.discriminant_square (F : CubicFrame P d) (h : P.IsCharacter d)
    (deg : Module.finrank ℚ (adjoin ℚ (Set.range d))=3) [IsGalois ℚ (adjoin ℚ (Set.range d))] :
    let K := adjoin ℚ (Set.range d)
    let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
    ∃ z : ℤ, ((z^2:ℤ):ℚ) = (∑ i,(F.r i:ℚ)^2)*Algebra.norm ℚ (∑ i,x i^2) := by
  classical
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  let R := cubicCharacterMatrix F.r F.τ d
  let D := cubicCodegrees F.r F.τ d
  let H := ∑ i,x i^2
  let f : ℚ := ∑ i,(F.r i:ℚ)^2
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  have gram : R*R.transpose=diagonal D := by
    ext i j
    by_cases eq : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact F.diag i
    · rw [Matrix.diagonal_apply_ne _ eq]
      exact F.orthogonal _ _ eq
  have eq : R.det^2 = ((f*Algebra.norm ℚ H:ℚ):ℂ) := by
    have v := congrArg Matrix.det gram
    rw [Matrix.det_mul, Matrix.det_transpose,←sq,Matrix.det_diagonal,Fin.prod_univ_succ] at v
    rw [v,Rat.cast_mul]
    congr 1
    · simp [D,cubicCodegrees,f]
    · change (∏ i, F.τ i (∑ j,d j^2))=algebraMap ℚ ℂ (Algebra.norm ℚ H)
      refine (Finset.prod_congr rfl (fun i _ => ?_)).trans
        ((F.σ.prod_comp (fun t => t H)).trans (Algebra.norm_eq_prod_embeddings ℚ ℂ H).symm)
      have e : (H:ℂ)=∑ j,d j^2 := by simp [H,x]
      exact (congrArg (F.τ i) e.symm).trans (F.lift_eq i H)
  have rm (i j) : R i j ∈ K := by
    cases i using Fin.cases with
    | zero => exact K.intCast_mem _
    | succ i =>
      let t : K := (F.τ i).toAlgHom.restrictNormal K (x j)
      have v : (t:ℂ)=F.τ i (d j) := (F.τ i).toAlgHom.restrictNormal_commutes K (x j)
      change F.τ i (d j) ∈ K
      rw [←v]
      exact t.property
  let T : Matrix (Fin 4) (Fin 4) K := fun i j => ⟨R i j,rm i j⟩
  have det : (T.det:ℂ)=R.det := K.val.toRingHom.map_det T
  have mem : R.det ∈ K := det ▸ T.det.property
  obtain ⟨q,hq⟩ := rational_of_square_in_cubic K deg mem eq
  have integral : IsIntegral ℤ R.det := IsIntegral.det (fun i j => by
    cases i using Fin.cases with
    | zero => exact isIntegral_algebraMap
    | succ i => exact (h.integral j).map (F.τ i).toRingEquiv.toRingHom.toIntAlgHom)
  have iq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp (show IsIntegral ℤ (q:ℂ) from hq ▸ integral)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change (z:ℚ)=q at hz
  refine ⟨z,?_⟩
  change ((z^2:ℤ):ℚ)=f*Algebra.norm ℚ H
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [show (z:ℂ)=R.det from (by exact_mod_cast hz : (z:ℂ)=(q:ℂ)).trans hq]
  simpa using eq

end Parameters
end CatLib.RankFour
