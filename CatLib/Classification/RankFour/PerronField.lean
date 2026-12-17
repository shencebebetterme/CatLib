/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:47:47 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.GradedConjugate
public import CatLib.FusionCategory.Sphericalization.SignedPerronBound
public import CatLib.Classification.RankThree.Codegrees.CodegreeGalois
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.FusionRing.Dimension.FPDimIntegrality

/-! # The ordinary dimension field of a nonspherical rank-four category -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization
open IntermediateField
open scoped ComplexConjugate IntermediateField Classical
namespace CatLib.RankFour

/-- An algebraic complex number outside a number field is moved by an
automorphism fixing every element of that field. -/
theorem exists_aut_fixing_field_moving {K : IntermediateField ℚ ℂ}
    (inc : K ≤ algebraicClosure ℚ ℂ) {z : ℂ} (hz : z ∈ algebraicClosure ℚ ℂ) (hn : z ∉ K) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x=x) ∧ σ z≠z := by
  let A := algebraicClosure ℚ ℂ
  let L := K.comap A.val
  let t : A := ⟨z,hz⟩
  have h : t ∉ Set.range (algebraMap L A) := by
    rintro ⟨x,eq⟩
    have he : ((x:L):A).val=z := congrArg Subtype.val eq
    apply hn
    rw [←he]
    exact x.property
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at h
  push Not at h
  obtain ⟨f,hf⟩ := h
  obtain ⟨σ,hσ⟩ := RankThree.extend_algebraicNumbers_aut f.toRingEquiv
  refine ⟨σ,?_,fun e => hf (Subtype.val_injective ((hσ t).symm.trans e))⟩
  intro x hx
  let y : L := ⟨⟨x,inc hx⟩,hx⟩
  exact (hσ (algebraMap L A y)).trans (congrArg Subtype.val (f.commutes y))

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A conjugate of the Perron character with the same global dimension can
only change signs. These signs grade the original category. -/
private theorem perron_sign_grading (d a : SimpleClass C → ℝ)
    (pos : ∀ i, 0<d i) (sat : ∀ i, |a i|=d i)
    (prod : ∀ i j, d i*d j=∑ l,(fusionMultiplicity ℂ i.rep j.rep l.rep:ℝ)*d l)
    (prod' : ∀ i j, a i*a j=∑ l,(fusionMultiplicity ℂ i.rep j.rep l.rep:ℝ)*a l)
    (unit : a (fusionUnitClass ℂ)=1) (moved : ∃ i, a i ≠ d i) :
    ∃ γ : FusionGrading ℂ C (Multiplicative (ZMod 2)), γ.IsFaithful := by
  classical
  let s (i : SimpleClass C) : ℝ := if a i<0 then -1 else 1
  have val i : s i * a i = d i := by
    rw [←sat i]
    by_cases h : a i<0
    · simp [s,h,abs_of_neg h]
    · simp [s,h,abs_of_nonneg (le_of_not_gt h)]
  let N (i j l : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep l.rep
  have signs (i j l) (nz : N i j l≠0) : s i*s j*a l=d l := by
    have le (k) : (N i j k:ℝ)*(s i*s j*a k) ≤ (N i j k:ℝ)*d k := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [←sat k]
      by_cases hi : a i<0 <;> by_cases hj : a j<0 <;> simp [s,hi,hj,le_abs_self,neg_le_abs]
    have eq : ∑ k,(N i j k:ℝ)*(s i*s j*a k) = ∑ k,(N i j k:ℝ)*d k := by
      calc
        _ = (s i*s j)*∑ k,(N i j k:ℝ)*a k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ = _ := by rw [←prod' i j,←prod i j,←val i,←val j]; ring
    exact mul_left_cancel₀ (by exact_mod_cast nz : (N i j l:ℝ)≠0)
      ((Finset.sum_eq_sum_iff_of_le (fun k _ => le k)).mp eq l (Finset.mem_univ _))
  let neg : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have negneg : neg*neg=1 := by decide
  let γ : FusionGrading ℂ C (Multiplicative (ZMod 2)) := {
    degree i := if a i<0 then neg else 1
    mul_degree i j l nz := by
      have m : N i j l≠0 := by
        intro h
        apply nz
        change (fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) i*(fusionClassBasis ℂ) j) l=0
        rw [fusionClassBasis_mul_coeff]
        exact_mod_cast h
      have h := (signs i j l m).trans (val l).symm
      have nz' : a l≠0 := by intro z; have := sat l; rw [z,abs_zero] at this; exact (pos l).ne this
      have t := mul_right_cancel₀ nz' h
      by_cases hi : a i<0 <;> by_cases hj : a j<0 <;> by_cases hl : a l<0 <;>
        simp [s,hi,hj,hl,negneg] at t ⊢ <;> norm_num at t }
  obtain ⟨i,hi⟩ := moved
  have negi : a i<0 := by
    by_contra! h
    exact hi ((abs_of_nonneg h).symm.trans (sat i))
  refine ⟨γ,fun g => ?_⟩
  rcases (show ∀ z : Multiplicative (ZMod 2), z=1 ∨ z=neg by decide) g with rfl|rfl
  · exact ⟨fusionUnitClass ℂ,by simp [γ,unit]⟩
  · exact ⟨i,by simp [γ,negi]⟩

/-- If an automorphism fixes the global Frobenius–Perron dimension but
moves a simple Frobenius–Perron dimension, its signs give a faithful
two-component grading. -/
theorem grading_of_fixed_globalFPDim (sd : SelfDualSimples C) (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ))
    (move : ∃ i : SimpleClass C, σ (fusionFPDim ℂ i.rep : ℂ) ≠ (fusionFPDim ℂ i.rep : ℂ)) :
    ∃ γ : FusionGrading ℂ C (Multiplicative (ZMod 2)), γ.IsFaithful := by
  classical
  let B := fusionBasedRingData (C := C) ℂ
  let u := fusionUnitClass (C := C) ℂ
  have hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
  let χ := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  let d (i : SimpleClass C) := χ (B.basis i)
  have pos i : 0<d i := B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) i
  have value i : fusionFPDim ℂ i.rep=d i := by
    rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
    rfl
  have du : d u=1 := by
    change χ ((fusionClassBasis ℂ) (fusionUnitClass ℂ))=1
    rw [fusionClassBasis_unit,map_one]
  let N (i j l : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep l.rep
  have prod (i j) : d i*d j=∑ l,(N i j l:ℝ)*d l := by
    change χ (B.basis i)*χ (B.basis j) = _
    rw [←map_mul,←B.sum_coeff_smul,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [zsmul_eq_mul,map_mul,map_intCast]
    change (((fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) i*(fusionClassBasis ℂ) j) l:ℤ):ℝ)*d l = _
    rw [fusionClassBasis_mul_coeff]
    norm_cast
  let v (i : SimpleClass C) := σ (d i:ℂ)
  have vu : v u=1 := by simp [v,du]
  have vm i j : v i*v j=∑ l,(N i j l:ℂ)*v l := by
    simpa [v] using congrArg (fun r : ℝ => σ (r:ℂ)) (prod i j)
  have real (i) : ((v i).re:ℂ)=v i := by
    have dv : fusionDualClass ℂ i = i := by
      let := simple_rightDual ℂ i.rep
      exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd i))).symm
    exact Complex.conj_eq_iff_re.mp ((fusionCharacter_dual_conj v vu vm i).symm.trans (congrArg v dv))
  let a i := (v i).re
  have rv (i) : (a i:ℂ)=v i := real i
  have au : a u=1 := by simp [a,vu]
  have am (i j) : a i*a j=∑ l,(N i j l:ℝ)*a l := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,rv] using vm i j
  have bound (i) : |a i|≤d i := by
    have h := SignedDimension.norm_le N (fun i j l => (N i j l:ℤ)) d
      (by intros;simp) pos prod v ⟨u,vu.trans_ne one_ne_zero⟩ (by simpa using vm) i
    rw [←real i,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have global : fusionGlobalFPDim (C := C) ℂ=∑ i,d i^2 := fusionGlobalFPDim_eq_basedRing ℂ
  have mass : ∑ i,a i^2=∑ i,d i^2 := by
    rw [global,Complex.ofReal_sum,map_sum] at fixD
    simp only [Complex.ofReal_pow,map_pow] at fixD
    change ∑ i,v i^2=∑ i,(d i:ℂ)^2 at fixD
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_pow,rv] using fixD
  have saturated (i) : |a i|=d i := by
    have le k : a k^2 ≤ d k^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (pos k).le).mpr (bound k)
    have h := (Finset.sum_eq_sum_iff_of_le (fun k _ => le k)).mp mass i (Finset.mem_univ _)
    exact le_antisymm (bound i) ((sq_le_sq₀ (pos i).le (abs_nonneg _)).mp (by simpa only [sq_abs] using h.ge))
  obtain ⟨i,hm⟩ := move
  apply perron_sign_grading d a pos saturated prod am au
  refine ⟨i,fun equal => hm ?_⟩
  rw [value]
  exact (real i).symm.trans (congrArg ((↑):ℝ→ℂ) equal)

/-- In a nonspherical rank-four category with self-dual simples, the
field generated by the global FP dimension contains every simple FP
dimension (the dimension-field consequence of Corollary 6.5). -/
theorem fpDim_mem_perronField_of_strict (sd : SelfDualSimples C) (hr : Fintype.card (SimpleClass C)=4)
    (gap : StrictPerronBounds sd) (i : SimpleClass C) :
    (fusionFPDim ℂ i.rep:ℂ) ∈ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯ := by
  let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
  let A := algebraicClosure ℚ ℂ
  have hi (j : SimpleClass C) : (fusionFPDim ℂ j.rep:ℂ) ∈ A := by
    let B := fusionBasedRingData (C := C) ℂ
    have u := (fusionBasedRingData_isFusion (C := C) ℂ).2
    have e := B.fpDim_integral u (B.isTransitive_of_unital u) (B.basis j)
    rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
    exact mem_algebraicClosure_iff'.mpr ((e.map (IsScalarTower.toAlgHom ℤ ℝ ℂ)).tower_top (A := ℚ))
  have hD : (fusionGlobalFPDim (C := C) ℂ:ℂ) ∈ A := by
    have h : fusionGlobalFPDim (C := C) ℂ=∑ j : SimpleClass C,fusionFPDim ℂ j.rep^2 := by
      unfold fusionGlobalFPDim
      congr
      exact Subsingleton.elim _ _
    rw [h,Complex.ofReal_sum]
    exact A.sum_mem (fun j _ => by rw [Complex.ofReal_pow];exact A.pow_mem (hi j) 2)
  by_contra h
  obtain ⟨σ,fixK,moves⟩ := exists_aut_fixing_field_moving (K := K) (adjoin_simple_le_iff.mpr hD) (hi i) h
  obtain ⟨γ,faith⟩ := grading_of_fixed_globalFPDim sd σ
    (fixK _ (mem_adjoin_simple_self ℚ _)) ⟨i,moves⟩
  let s := FusionCenter.simpleDoubleDualIso (C := C) ℂ
  exact ((strictPerronBounds_iff sd s).mp gap) (conjugate_dimension_of_nontrivial_grading sd hr γ faith s)

/-- The field containment specialized to a nonspherical category. -/
theorem fpDim_mem_perronField (sd : SelfDualSimples C) (hr : Fintype.card (SimpleClass C)=4)
    (none : ¬AdmitsSphericalStructure C) (i : SimpleClass C) :
    (fusionFPDim ℂ i.rep:ℂ) ∈ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯ :=
  fpDim_mem_perronField_of_strict sd hr (strictPerronBounds_of_nonspherical sd none) i

end CatLib.RankFour
