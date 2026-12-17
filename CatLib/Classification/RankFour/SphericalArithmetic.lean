/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:07:13 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.PivotalCharacterMoments
public import CatLib.FusionCategory.Center.CodegreeFirstMoment
public import CatLib.FusionRing.Dimension.CasimirCharacterSpectrum
public import CatLib.NumberTheory.CodegreeNorm

/-! # Algebraic constraints on all conjugates of the spherical global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter CatLib.CharacterProjector
open CatLib.SelfDualSphericalization CatLib.CasimirSignBlocks Polynomial Matrix
open scoped Classical Matrix Polynomial

set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

theorem Parameters.RealCharacterFrame.casimir_polynomial {P : Parameters} {d : Fin 4 → ℝ}
    (R : P.RealCharacterFrame d) :
    tensorCasimirPolynomial P.tensor=∏ j,(X-Polynomial.C (R.degree j : ℂ)) := by
  let A i := Matrix.of (fun k l => (P.tensor i k l : ℝ))
  have sym i : (A i)ᵀ=A i := by
    ext k l
    change (P.tensor i l k : ℝ)=(P.tensor i k l:ℝ)
    fin_cases i <;> fin_cases k <;> fin_cases l <;> rfl
  have eq := character_casimir_charpoly A R.row (fun i j => R.row j i) R.independent sym R.diagonalizes
  have eq' := congrArg (Polynomial.map Complex.ofRealHom) eq
  rw [Polynomial.map_prod] at eq'
  simp only [Polynomial.map_sub,map_X,map_C] at eq'
  convert eq' using 1
  · rw [←Matrix.charpoly_map]
    apply congrArg Matrix.charpoly
    ext i j
    change CasimirSignBlocks.casimir (fun k => Matrix.of (fun i j => (P.tensor k i j:ℂ))) i j =
      Complex.ofReal (CasimirSignBlocks.casimir A i j)
    simp [A,CasimirSignBlocks.casimir,Matrix.sum_apply,Matrix.mul_apply]
  · exact Finset.prod_congr rfl fun j _ => rfl

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Every embedding of the spherical dimension character is a real
multiplicative row in a full orthogonal frame. -/
theorem spherical_conjugate_frame (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let d (i : Fin 4) := (σ (pivotalDimension ℂ p (e i).rep)).re
    Nonempty ((Parameters.read (ordinaryTensor e)).RealCharacterFrame d) := by
  intro d
  have val i : (d i:ℂ)=σ (pivotalDimension ℂ p (e i).rep) :=
    Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ _)
  have eq := read_ordinaryTensor sd e hu
  apply Parameters.exists_realCharacterFrame _ (eq ▸ ordinaryTensor_associative e)
  constructor
  · have h : pivotalDimension ℂ p (e 0).rep=1 := hu ▸
      (congrArg (TensorCategory.unitEndEquiv (C:=C) (k:=ℂ)).symm
        (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    change (σ (pivotalDimension ℂ p (e 0).rep)).re=1
    rw [h,map_one,Complex.one_re]
  · intro i j
    have h := (pivotalDimension_tensor ℂ p (e i).rep (e j).rep).symm.trans
      (pivotalDimension_sum_simples ℂ p _)
    rw [← e.sum_comp] at h
    suffices (d i:ℂ)*d j=∑ k,((Parameters.read (ordinaryTensor e)).tensor i j k : ℂ)*(d k:ℂ) by
      exact_mod_cast this
    simpa [eq,val,ordinaryTensor,categoryTable,fusionMultiplicity] using congrArg σ h

/-- At every rational embedding, the spherical codegree divides by every
Casimir root integrally. The first two real moments give affine bounds in
that same spherical codegree, with rational coefficients. -/
theorem spherical_conjugate_constraints (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let G := ∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2
    let P := Parameters.read (ordinaryTensor e)
    let B := tensorCasimirPolynomial P.tensor
    let w := (reciprocalSquareMoment B).re
    B.eval (σ G)=0 ∧ (∀ y : ℂ,B.eval y=0 → 0<y.re ∧ IsIntegral ℤ (σ G/y)) ∧
      (2*w-1)*(σ G).re≤1 ∧ (9*w-31/10)*(σ G).re≤44 := by
  classical
  intro G P B w
  let d (i : Fin 4) := (σ (pivotalDimension ℂ p (e i).rep)).re
  obtain ⟨R⟩ := spherical_conjugate_frame sd e hu p hs σ
  change P.RealCharacterFrame d at R
  have poly : B=∏ a,(X-Polynomial.C (R.degree a:ℂ)) := R.casimir_polynomial
  have val i : (d i:ℂ)=σ (pivotalDimension ℂ p (e i).rep) :=
    Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ _)
  have global : σ G=(R.degree 0:ℂ) := by
    rw [show G=∑ i,pivotalDimension ℂ p (e i).rep^2 from (e.sum_comp _).symm,
      Parameters.RealCharacterFrame.degree,R.first]
    simp only [map_sum,map_pow,Complex.ofReal_sum,Complex.ofReal_pow,val]
  have W : w=∑ a,(R.degree a)⁻¹^2 := by
    dsimp only [w]
    rw [poly,reciprocalSquareMoment_roots _ (fun a => by exact_mod_cast (R.degree_pos a).ne')]
    simp only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]
  obtain ⟨χ,inj,codeg⟩ := real_frame_ring_characters sd e hu σ R
  obtain ⟨b,hb⟩ := InducedUnit.constituents_of_selfDual_characters p hs sd χ inj
  have atom := codegree_atom_mass p hs sd σ χ inj
  simp only [map_pow,map_inv₀,codeg,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_re,←W] at atom
  refine ⟨?_,?_,?_⟩
  · rw [global,poly,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  · intro y root
    rw [poly,eval_prod] at root
    obtain ⟨a,_,ha⟩ := Finset.prod_eq_zero_iff.mp root
    have ya : y=(R.degree a : ℂ) := sub_eq_zero.mp (by simpa using ha)
    rw [ya]
    refine ⟨R.degree_pos a,?_⟩
    have int := (pivotalDimension_isIntegral ℂ p (b a).1.rep.1).map (σ.toAlgHom.restrictScalars ℤ)
    change IsIntegral ℤ (σ (pivotalDimension ℂ p (b a).1.rep.1)) at int
    simpa only [hb,map_div₀,codeg] using int
  have one := twistOne_first_moment p hs σ global
  obtain ⟨two,_⟩ := spherical_short_indicator_bounds p hs σ
  change 9*(σ G).re*_≤3*(σ G).re+4+2*_ at two
  rw [global,Complex.ofReal_re] at two ⊢
  have norm i : ‖σ (pivotalDimension ℂ p (e i).rep)‖=|d i| := by
    rw [←val,Complex.norm_real,Real.norm_eq_abs]
  have S : (∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖)=∑ i,|d i| := by
    rw [←e.sum_comp];simp only [norm]
  have sum : (∑ i,|d i|) ≤ R.degree 0/20+20 := by
    have per i : |d i| ≤ (d i)^2/20 + 5 := by
      nlinarith only [sq_nonneg (|d i|-10),sq_abs (d i)]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => per i)
    simp [Finset.sum_add_distrib,←Finset.sum_div] at h
    rw [Parameters.RealCharacterFrame.degree,R.first]
    linarith only [h]
  have pos := R.degree_pos 0
  have eq := div_mul_cancel₀ (1:ℝ) pos.ne'
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right (show 2*w≤1+1/R.degree 0 by linarith only [one,atom]) pos.le,eq]
  · rw [S] at two
    nlinarith only [two,sum,mul_le_mul_of_nonneg_left atom pos.le]

end CatLib.RankFour
