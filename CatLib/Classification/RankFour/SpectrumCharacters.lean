/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:05:02 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicInducedUnit
public import CatLib.Classification.RankFour.PairedCharacterFrame

/-! # Cover characters realizing a prescribed list of Casimir roots -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization FusionCenter CharacterProjector Matrix Polynomial
open scoped Classical CatLib.SelfDualSphericalization.Cover

/-- Match a list of linear factors to the rows of a character table,
retaining multiplicities when several characters have the same codegree. -/
private theorem match_roots (a b : Fin 4 → ℂ)
    (eq : ∏ i, (X-C (a i)) = ∏ i, (X-C (b i))) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i, b (π i)=a i := by
  have roots (v : Fin 4 → ℂ) : (∏ i,(X-C (v i))).roots=Finset.univ.val.map v := by
    convert roots_multiset_prod_X_sub_C (Finset.univ.val.map v) using 2
    simp [Finset.prod]
  have counts := congrArg Polynomial.roots eq
  rw [roots,roots] at counts
  have fibers (z : ℂ) : Nonempty ({i // a i=z} ≃ {i // b i=z}) := by
    apply Fintype.card_eq.mp
    have h := congrArg (Multiset.count z) counts
    simp only [Multiset.count_map,←Finset.filter_val,eq_comm (a := z)] at h
    simpa only [Fintype.card_subtype,Finset.card_def] using h
  exact ⟨Equiv.ofFiberEquiv (fun z => (fibers z).some),Equiv.ofFiberEquiv_map _⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) [Fintype (SimpleClass (Cover sd))]

/-- An ordinary or signed factorization lifts to distinct characters of the
spherical cover. The quotient halves their formal codegrees. -/
theorem cover_characters_of_spectrum (hu : e 0=fusionUnitClass ℂ) (odd : Bool)
    (f : Fin 4 → ℝ)
    (split : tensorCasimirPolynomial (if odd then signedTensor sd e else ordinaryTensor e) =
      ∏ i, (X-Polynomial.C (f i:ℂ))) :
    ∃ χ : Fin 4 ↪ (GrothendieckRing (Cover sd) →+* ℂ), ∀ i,
      codegree (χ i)/2=(f i:ℂ) ∧ χ i (GrothendieckRing.of (signObject sd))=if odd then -1 else 1 := by
  let A := if odd then signedTensor sd e else ordinaryTensor e
  let P := Parameters.read A
  have table : P.tensor=A := by cases odd <;> first | exact read_signedTensor sd e hu | exact read_ordinaryTensor sd e hu
  have assoc : Associative P.tensor := by rw [table]; cases odd <;> first | exact signedTensor_associative sd e | exact ordinaryTensor_associative e
  have fac : tensorCasimirPolynomial P.tensor=∏ i,(X-Polynomial.C (f i:ℂ)) := table ▸ split
  have root : (tensorCasimirPolynomial P.tensor).eval (f 0:ℂ)=0 := by
    rw [fac,eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  obtain ⟨d,ch,_⟩ := P.exists_character_of_casimir_root assoc _ root
  have real : P.IsCharacter (fun i => (d i).re) := by
    refine ⟨by simp [ch.1],fun i j => ?_⟩
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,ch.real,ch.2]
  obtain ⟨R⟩ := P.exists_realCharacterFrame assoc _ real
  obtain ⟨π,order⟩ := match_roots _ _ (fac.symm.trans R.casimirPolynomial)
  let row (i k : Fin 4) : ℂ := R.row (π i) k
  have char (i) : P.IsCharacter (row i) := by
    refine ⟨by dsimp [row]; exact_mod_cast (R.character (π i)).1, fun j k => ?_⟩
    dsimp only [row]
    exact_mod_cast (R.character (π i)).2 j k
  choose χ val cg using fun i => cubic_cover_row sd e hu odd P table (row i) (char i)
  have inj : Function.Injective χ := by
    intro i j h
    apply π.injective
    apply (linearIndependent_row_iff_isUnit.mpr R.independent).injective
    funext k
    have v := congrArg (fun ψ : GrothendieckRing (Cover sd) →+* ℂ => ψ
      (GrothendieckRing.of (simpleClasses sd (false,e k)).rep)) h
    simpa [val,row] using v
  refine ⟨⟨χ,inj⟩, fun i => ⟨?_,?_⟩⟩
  · change codegree (χ i)/2=_
    rw [cg,←order]
    simp [row,Parameters.RealCharacterFrame.degree]
  · change χ i _=_
    rw [←GrothendieckRing.of_iso (RankThree.negativeUnitRepIso sd),←hu,val,(char i).1]
    cases odd <;> simp

end CatLib.RankFour
