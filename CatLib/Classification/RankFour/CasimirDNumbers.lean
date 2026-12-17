/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:24:19 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Dimension.CodegreeDNumber
public import CatLib.Classification.RankFour.CasimirMomentBridge

/-! # Every root of either categorical rank-four Casimir is a d-number -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib FusionCenter SelfDualSphericalization CharacterProjector Polynomial
open scoped Polynomial Classical
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The ordinary and signed tests of §12 apply to every root of either
Casimir, including codegrees other than the spherical dimension of the cover. -/
theorem casimir_root_isDNumber (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) {y : ℂ}
    (root : (tensorCasimirPolynomial (ordinaryTensor e) * tensorCasimirPolynomial (signedTensor sd e)).eval y = 0) :
    IsDNumber y := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
  obtain ⟨χ,_,poly⟩ := cover_casimir_factorization sd e
  have int : IsIntegral ℤ y := by
    let R := (Parameters.read (ordinaryTensor e)).casimir.charpoly
    let S := (Parameters.read (signedTensor sd e)).casimir.charpoly
    refine ⟨R*S,Matrix.charpoly_monic _ |>.mul (Matrix.charpoly_monic _),?_⟩
    have id (t : SignedTensor) (h : (Parameters.read t).tensor=t) :
        (tensorCasimirPolynomial t).eval y = aeval y (Parameters.read t).casimir.charpoly := by
      conv_lhs => rw [← h,tensorCasimirPolynomial_parameters]
      rw [aeval_def,eval₂_eq_eval_map]; rfl
    change aeval y (R*S) = 0
    simpa only [map_mul,R,S,eval_mul,id _ (read_ordinaryTensor sd e hu),id _ (read_signedTensor sd e hu)] using root
  rw [poly,eval_prod] at root
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp root
  have eq : y = codegree (χ i)/2 := sub_eq_zero.mp (by simpa using hi)
  have two : IsDNumber (2 : ℂ) := by
    apply (isDNumber_iff_integral_ratios (show IsIntegral ℤ (2 : ℂ) from isIntegral_intCast (2 : ℤ))).mpr
    intro σ
    rw [map_ofNat,div_self (two_ne_zero : (2:ℂ) ≠ 0)]
    exact isIntegral_one
  rw [eq] at int ⊢
  exact (spherical_codegree_isDNumber (coverPivotal sd) (coverPivotal_spherical sd)
    (fun i => cover_selfDual sd i.rep) (χ i)).div two int

/-- Every irreducible monic factor from either actual spectrum satisfies
all the integer coefficient divisibilities, including the middle ones. -/
theorem casimir_irreducible_ostrik (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (g : ℤ[X]) (mon : g.Monic) (irr : Irreducible g)
    (div : g.map (algebraMap ℤ ℂ) ∣ tensorCasimirPolynomial (ordinaryTensor e) *
      tensorCasimirPolynomial (signedTensor sd e)) : OstrikCoefficientCriterion g := by
  have pos := mon.natDegree_pos_of_not_isUnit irr.not_isUnit
  have deg : g.degree ≠ 0 := (natDegree_pos_iff_degree_pos.mp pos).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap ℤ ℂ) Int.cast_injective g deg
  have root : aeval z g = 0 := hz
  obtain ⟨q,hq⟩ := div
  have isRoot := casimir_root_isDNumber sd e hu (y := z) (by rw [hq,eval_mul,eval_map,hz,zero_mul])
  have integral : IsIntegral ℤ z := ⟨g,mon,root⟩
  obtain ⟨r,hr⟩ := minpoly.isIntegrallyClosed_dvd integral root
  have ur : IsUnit r := (irr.isUnit_or_isUnit hr).resolve_left (minpoly.not_isUnit ℤ z)
  have eq : g = minpoly ℤ z := eq_of_monic_of_associated mon (minpoly.monic integral)
    (mul_one (minpoly ℤ z) ▸ hr.symm ▸ Associated.mul_left _ (associated_one_iff_isUnit.mpr ur))
  exact eq ▸ (isDNumber_iff_minpoly_coeff_dvd integral).mp isRoot

end CatLib.RankFour
