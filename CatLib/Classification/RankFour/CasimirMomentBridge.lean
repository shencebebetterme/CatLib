/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:28:19 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.Rules

public import CatLib.Classification.RankFour.SphericalSecondMoment
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Sphericalization.SignedCharacters
public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.FusionRing.Dimension.CasimirCharacterSpectrum
public import CatLib.FusionRing.Dimension.ReciprocalPolynomial

/-! # The two Casimir polynomials and the actual central mass -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization
open CatLib.CharacterProjector CatLib.CasimirSignBlocks Matrix Polynomial
open scoped Matrix Polynomial Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

/-- The characteristic polynomial of the Casimir of an integer tensor,
viewed over the scalar field of the complex categorification. -/
def tensorCasimirPolynomial (t : SignedTensor) : ℂ[X] :=
  (casimir (fun k => Matrix.of (fun i j => (t k i j : ℂ)))).charpoly

/-- The reciprocal moment is rational, even for repeated or non-rational
Casimir eigenvalues, since the tensor has integer entries. -/
theorem tensorCasimirMoment_rational (t : SignedTensor) :
    ∃ q : ℚ, reciprocalSquareMoment (tensorCasimirPolynomial t) = (q : ℂ) := by
  let P : ℤ[X] := (casimir (fun k => Matrix.of (t k))).charpoly
  have cast : tensorCasimirPolynomial t = P.map (Int.castRingHom ℂ) := by
    rw [← Matrix.charpoly_map]
    apply congrArg Matrix.charpoly
    ext i j
    simp [casimir,Matrix.sum_apply,Matrix.mul_apply]
  refine ⟨reciprocalSquareMoment (P.map (Int.castRingHom ℚ)),?_⟩
  rw [cast]
  simp [reciprocalSquareMoment]

theorem tensorCasimirPolynomial_parameters (p : Parameters) :
    tensorCasimirPolynomial p.tensor = p.casimir.charpoly.map (Int.castRingHom ℂ) := by
  rw [← Matrix.charpoly_map]
  apply congrArg Matrix.charpoly
  ext i j
  simp [casimir,Parameters.casimir,Matrix.sum_apply,Matrix.mul_apply]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
  [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

omit [Fintype (SimpleClass C)] in
/-- The ordinary and signed Casimir roots together, with multiplicity,
are half of the eight cover codegrees. -/
theorem cover_casimir_factorization :
    ∃ χ : (Fin 4 ⊕ Fin 4) → GrothendieckRing (Cover sd) →+* ℂ,
      (∀ i j, i ≠ j → ∃ l : SimpleClass (Cover sd),
        χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) ∧
      tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e) =
        ∏ j, (X-Polynomial.C (codegree (χ j)/2)) := by
  let I := Fin 4 ⊕ Fin 4
  let label : I ≃ SimpleClass (Cover sd) := ((Equiv.boolProdEquivSum (Fin 4)).symm.trans
    (Equiv.prodCongr (Equiv.refl Bool) e)).trans (simpleClasses sd)
  obtain ⟨ξ,diff⟩ := InducedUnit.exists_full_character_family (coverPivotal sd)
    (SelfDualSphericalization.coverFusionMultiplicity_comm sd)
  let χ (i : I) := ξ (label i)
  have sep (i j : I) (h : i ≠ j) := diff _ _ (label.injective.ne h)
  refine ⟨χ,sep,?_⟩
  let M : Matrix I I ℂ := Matrix.of (fun i j => χ i (GrothendieckRing.of (label j).rep))
  have inj : Function.Injective χ := by
    intro i j h
    by_contra ne
    obtain ⟨l,neq⟩ := sep i j ne
    exact neq (congrArg (fun ρ : GrothendieckRing (Cover sd) →+* ℂ => ρ (GrothendieckRing.of l.rep)) h)
  have invertible : IsUnit M := by
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    simpa [M] using characterRows_linearIndependent ((simpleBasis (C := Cover sd) ℂ).reindex label.symm) χ inj
  let P (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun i j => (signMultiplicity sd false (e k) (e i) (e j) : ℂ))
  let N (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun i j => (signMultiplicity sd true (e k) (e i) (e j) : ℂ))
  let A (k : Fin 4) := fromBlocks (P k) (N k) (N k) (P k)
  let F (k i j : I) := fusionMultiplicity ℂ (label k).rep (label i).rep (label j).rep
  have entry (k : Fin 4) (i j : I) : A k i j = (F (Sum.inl k) i j : ℂ) := by
    rcases i with i|i <;> rcases j with j|j <;>
      change (_ : ℂ) = (fusionMultiplicity ℂ _ _ _ : ℂ) <;>
      simp [A,P,N,label,Equiv.boolProdEquivSum,signed_multiplicity_rep]
  have symmetric (k : Fin 4) : (A k)ᵀ = A k := by
    ext i j
    rw [Matrix.transpose_apply,entry,entry]
    exact congrArg Nat.cast (fusionMultiplicity_swap_last _ _ _ (cover_selfDual sd (label (Sum.inl k)).rep).some)
  have product (t i j : I) : M t i*M t j = ∑ l, (F i j l : ℂ)*M t l := by
    dsimp only [M,Matrix.of_apply,F]
    rw [← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ]
    rw [← label.sum_comp]
    simp [fusionMultiplicity,zsmul_eq_mul]
  let v (k : Fin 4) (t : I) := M t (Sum.inl k)
  have eigen (k) : M*A k = diagonal (v k)*M := by
    ext t j
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    calc
      _ = ∑ l, (F (Sum.inl k) j l : ℂ)*M t l := Finset.sum_congr rfl fun l _ => by
        have sy : A k l j = A k j l := congrArg (fun m : Matrix I I ℂ => m j l) (symmetric k)
        rw [← entry,sy]
        exact mul_comm .. 
      _ = _ := (product t (Sum.inl k) j).symm
  have square (t : I) (k : Fin 4) : M t (Sum.inr k)^2 = M t (Sum.inl k)^2 := by
    rw [pow_two,pow_two,product,product]
    apply Finset.sum_congr rfl
    intro l _
    congr 2
    rcases l with l|l <;> simp [F,label,Equiv.boolProdEquivSum,signed_multiplicity_rep]
  have cg (t) : codegree (χ t)/2 = ∑ k, (v k t)^2 := by
    rw [codegree,← label.sum_comp]
    change (∑ l : Fin 4 ⊕ Fin 4, M t l^2) / 2 = _
    rw [Fintype.sum_sum_type]
    simp only [square,v]
    ring
  have plus (k) : P k + N k = Matrix.of (fun i j => (ordinaryTensor e k i j : ℂ)) := by
    ext i j
    change (signMultiplicity sd false (e k) (e i) (e j) : ℂ) + (signMultiplicity sd true (e k) (e i) (e j) : ℂ) =
      (((fusionMultiplicity ℂ (e k).rep (e i).rep (e j).rep : ℕ) : ℤ) : ℂ)
    exact_mod_cast signMultiplicity_add sd (e k) (e i) (e j)
  have minus (k) : P k - N k = Matrix.of (fun i j => (signedTensor sd e k i j : ℂ)) := by
    ext i j
    simp [P,N,signedTensor,signedCoefficient]
  have blocks := (cover_charpolys P N).1
  simp only [plus,minus] at blocks
  rw [show tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e) =
    (casimir A).charpoly from blocks.symm,character_casimir_charpoly A M v invertible symmetric eigen]
  simp only [cg]

omit [Fintype (SimpleClass C)] in
/-- Unconditional mass of a squared-twist-one sector in terms of the
ordinary and signed integer Casimir polynomials. Each repeated root enters
with its algebraic multiplicity. -/
theorem casimir_forced_sector :
    ∃ T : Finset (SimpleClass (Center (Cover sd))),
      (∀ b ∈ T, centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b = 1) ∧
      ∑ b ∈ T, centerWeight (coverPivotal sd) b =
        (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e)) +
         reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e)))/2 := by
  let I := Fin 4 ⊕ Fin 4
  obtain ⟨χ,sep,poly⟩ := cover_casimir_factorization sd e
  have card : Fintype.card I = Fintype.card (SimpleClass (Cover sd)) :=
    Fintype.card_congr (((Equiv.boolProdEquivSum (Fin 4)).symm.trans
      (Equiv.prodCongr (Equiv.refl Bool) e)).trans (simpleClasses sd))
  obtain ⟨T,_,tw,wt⟩ := forced_sector_of_characters sd χ card sep
  refine ⟨T,tw,?_⟩
  have nz (j) : codegree (χ j) ≠ 0 := by
    have h := (InducedUnit.codegree_positive (χ j) (fun i =>
      congrArg (χ j) (GrothendieckRing.of_iso (cover_selfDual sd i.rep).some.symm))).1
    intro eq
    simp [eq] at h
  let P := tensorCasimirPolynomial (ordinaryTensor e)
  let Q := tensorCasimirPolynomial (signedTensor sd e)
  have cn : (P*Q).coeff 0 ≠ 0 := by
    change (tensorCasimirPolynomial _*tensorCasimirPolynomial _).coeff 0 ≠ 0
    rw [poly,← Polynomial.constantCoeff_apply,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by simp [nz]
  rw [Polynomial.mul_coeff_zero] at cn
  have moment := congrArg reciprocalSquareMoment poly
  change reciprocalSquareMoment (P*Q) = _ at moment
  rw [reciprocalSquareMoment_mul _ _ (left_ne_zero_of_mul cn) (right_ne_zero_of_mul cn),
    reciprocalSquareMoment_roots _ (fun i => div_ne_zero (nz i) (by norm_num))] at moment
  rw [wt]
  change _ = (reciprocalSquareMoment P + reciprocalSquareMoment Q)/2
  rw [moment,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp [nz j]

/-- Lemma 3.2 with both reciprocal moments read directly from the two
integer Casimir polynomials. No hypothesis on the degree of the dimension
field, and no positivity assumption on the chosen spherical character,
is needed. -/
theorem casimir_second_moment (hu : e 0 = fusionUnitClass ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let E := (σ (signedSquaredDimension sd)).re
    let u := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
    let v := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
    E*(u+v-1) ≤ 1+Real.sqrt (3*(E-1)) := by
  intro E u v
  obtain ⟨T,tw,mass⟩ := casimir_forced_sector sd e
  have h := square_sector_bound (coverPivotal sd) (coverPivotal_spherical sd) σ T tw
  have hD : (σ (∑ i : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) i.rep^2)).re =
      2*E := by
    rw [cover_dimension_eq_twice,map_mul,map_ofNat,Complex.mul_re]
    change (2:ℂ).re*E-(2:ℂ).im*_ = _
    norm_num
  have fixed (t : SignedTensor) : σ (reciprocalSquareMoment (tensorCasimirPolynomial t)) =
      reciprocalSquareMoment (tensorCasimirPolynomial t) := by
    obtain ⟨q,hq⟩ := tensorCasimirMoment_rational t
    simp [hq]
  have m : (σ (∑ b ∈ T, centerWeight (coverPivotal sd) b)).re = (u+v)/2 := by
    rw [mass,map_div₀,map_add,fixed,fixed,map_ofNat]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.add_re]
  rw [hD,m,← (simpleClasses sd).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool] at h
  simp only [dimension_signed_simple,ite_true,Bool.false_eq_true,ite_false,map_neg,norm_neg] at h
  exact (show E*(u+v-1) ≤ ∑ i : SimpleClass C, ‖σ (positiveLiftDimension sd i)‖ by linarith only [h]).trans
    (rank_four_signed_norm_sum sd e hu σ)

end CatLib.RankFour
