/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:43:29 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.ComplementaryVieta

/-! # Fields of the complementary codegrees

The central projector expresses each Casimir eigenvalue as a quotient
of dimensions of the spherical cover. Thus both spectra lie in the
field of the selected dimensions. A nonrational complementary pair in
the quadratic case is exchanged by the nontrivial embedding.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization FusionCenter CharacterProjector IntermediateField Polynomial
open scoped Classical Polynomial
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- All ordinary and signed codegrees belong to the signed dimension field. -/
theorem casimir_root_mem_signed_field (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) {z : ℂ}
    (nz : z≠0) (root : (tensorCasimirPolynomial (ordinaryTensor e)*tensorCasimirPolynomial (signedTensor sd e)).eval z=0) :
    z∈signedDimensionField sd := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (CategoryTheory.Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center (Cover sd)))
  obtain ⟨χ,_,poly⟩ := cover_casimir_factorization sd e
  rw [poly,eval_prod] at root
  obtain ⟨i,_,eq⟩ := Finset.prod_eq_zero_iff.mp root
  have ratio : z=codegree (χ i)/2 := sub_eq_zero.mp (by simpa using eq)
  obtain ⟨Y,hY⟩ := signed_codegree_quotient_dimension sd (χ i) nz (by linear_combination -2*ratio)
  let K := (signedDimensionField sd).toSubfield
  have dim (j) : positiveLiftDimension sd j∈K := subset_adjoin ℚ _ ⟨j,rfl⟩
  have di : pivotalDimension ℂ (coverPivotal sd) Y∈K := by
    rw [pivotalDimension_sum_simples ℂ (coverPivotal sd) Y]
    apply K.sum_mem
    intro j _
    apply K.mul_mem (natCast_mem K _)
    obtain ⟨⟨b,l⟩,rfl⟩ := (simpleClasses sd).surjective j
    rw [dimension_signed_simple]
    cases b <;> simp [dim]
  have E := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
  rw [cover_dimension_eq_twice] at E
  have nonzero : signedSquaredDimension sd≠0 := right_ne_zero_of_mul E
  have equal : z=signedSquaredDimension sd/pivotalDimension ℂ (coverPivotal sd) Y := by rw [←hY];field_simp
  rw [equal]
  exact K.div_mem (K.sum_mem (fun i _ => K.pow_mem (dim i) 2)) di

/-- A nonrational complementary eigenvalue in either quadratic sector is
exchanged with the other complementary eigenvalue by conjugation. -/
theorem QuadraticSpectrumData.complement_conjugate_of_spectrum (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (S : QuadraticSpectrumData sd e) (odd : Bool) :
    let f := if odd then S.g else S.f
    (¬∃ q : ℚ,(q:ℝ)=f 2) →
      S.τ (f 2:ℂ)=(f 3:ℂ) ∧ S.τ (f 3:ℂ)=(f 2:ℂ) ∧ f 2≠f 3 := by
  intro f irrational
  let : FiniteDimensional ℚ (signedDimensionField sd) := (signedDimensionField_finite sd).1
  let T := if odd then signedTensor sd e else ordinaryTensor e
  have pos (i) : 0<f i := by cases odd;exacts [S.f_pos i,S.g_pos i]
  have poly : tensorCasimirPolynomial T=∏ i,(X-Polynomial.C (f i:ℂ)) := by cases odd;exacts [S.ordinary,S.signed]
  have rt : (tensorCasimirPolynomial T).eval (f 2:ℂ)=0 := by
    rw [poly,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ 2) (by simp)
  have mem : (f 2:ℂ)∈signedDimensionField sd := by
    apply casimir_root_mem_signed_field sd e (by exact_mod_cast (pos 2).ne')
    rw [eval_mul]
    cases odd
    exacts [mul_eq_zero_of_left rt _,mul_eq_zero_of_right _ rt]
  have moved : S.τ (f 2:ℂ)≠(f 2:ℂ) := by
    intro fixed
    let x : signedDimensionField sd := ⟨_,mem⟩
    have tr := (S.pair x).1
    change ((Algebra.trace ℚ (signedDimensionField sd) x:ℚ):ℂ)=(f 2:ℂ)+S.τ (f 2:ℂ) at tr
    rw [fixed] at tr
    apply irrational
    refine ⟨Algebra.trace ℚ (signedDimensionField sd) x/2,?_⟩
    exact_mod_cast (show ((Algebra.trace ℚ (signedDimensionField sd) x/2:ℚ):ℂ)=(f 2:ℂ) by
      push_cast;linear_combination (1/2:ℂ)*tr)
  obtain ⟨t,n,sum,prod⟩ := S.vieta_of_spectrum sd e hu odd
  have sum' : (t:ℂ)=(f 2:ℂ)+(f 3:ℂ) := by exact_mod_cast sum
  have prod' : (n:ℂ)=(f 2:ℂ)*(f 3:ℂ) := by exact_mod_cast prod
  have poly' : (f 2:ℂ)^2-t*(f 2:ℂ)+n=0 := by rw [sum',prod'];ring
  have poly'' := congrArg S.τ poly'
  simp only [map_add,map_sub,map_pow,map_mul,map_intCast,map_zero] at poly''
  have fact : (S.τ (f 2:ℂ)-(f 2:ℂ))*(S.τ (f 2:ℂ)-(f 3:ℂ))=0 := by
    linear_combination poly''+S.τ (f 2:ℂ)*sum'-prod'
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr moved))
  exact ⟨eq,eq ▸ (trace_conjugate S.pair mem).2,fun h => moved (eq.trans (congrArg ((↑):ℝ→ℂ) h.symm))⟩

/-- Galois conjugacy of the irrational complementary pair for a nonspherical category. -/
theorem QuadraticSpectrumData.complement_conjugate (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (_ns : ¬AdmitsSphericalStructure C) (S : QuadraticSpectrumData sd e) (odd : Bool) :
    let f := if odd then S.g else S.f
    (¬∃ q : ℚ,(q:ℝ)=f 2) →
      S.τ (f 2:ℂ)=(f 3:ℂ) ∧ S.τ (f 3:ℂ)=(f 2:ℂ) ∧ f 2≠f 3 :=
  S.complement_conjugate_of_spectrum sd e hu odd

end CatLib.RankFour
