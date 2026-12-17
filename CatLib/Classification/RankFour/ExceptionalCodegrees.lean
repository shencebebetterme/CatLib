/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:03:46 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.ExceptionalCharacterOrbits
public import CatLib.Classification.RankFour.PivotalCharacterMoments
public import CatLib.FusionCategory.Center.CodegreeFirstMoment
public import CatLib.FusionCategory.Center.GaloisColumns
public import CatLib.FusionCategory.Dimension.SphericalPerron

/-! # Formal-codegree identities for the exceptional spherical category -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Exceptional
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization FusionCenter CharacterProjector InducedUnit
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C]

section
variable [Abelian C] [MonoidalCategory C] [Fintype (SimpleClass C)]

theorem code_act (σ : G) (χ : GrothendieckRing C →+* ℂ) : codegree (act σ χ)=σ (codegree χ) := by
  simp [codegree,act]

end

variable [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem code_real_positive (sd : SelfDualSimples C) (χ : GrothendieckRing C →+* ℂ) :
    0<(codegree χ).re ∧ ((codegree χ).re:ℂ)=codegree χ := by
  obtain ⟨pos,real⟩ := codegree_positive χ (fun i => congrArg χ (GrothendieckRing.of_iso (sd i).some.symm))
  exact ⟨pos,Complex.ext rfl (by simp [real])⟩

/-- The reciprocals of a complete list of distinct characters sum to one
even when some conjugate codegrees coincide. -/
theorem sum_reciprocals (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (χ : Fin 4 → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    ∑ a,(codegree (χ a))⁻¹=1 := by
  let R (a i : Fin 4) := χ a (GrothendieckRing.of (e i).rep)
  let u := e.symm (fusionUnitClass ℂ)
  let N (i j k : Fin 4) : ℂ := categoryTable ℂ e i j k
  have unit (a) : R a u=1 := by simp [R,u,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit]
  have mult (a i j) : R a i*R a j=∑ k,N i j k*R a k := by
    dsimp only [R,N]; rw [←map_mul,categoryTable_grothendieck_mul ℂ e]; simp [zsmul_eq_mul]
  have sym (i j k) : N i j k=N i k j :=
    congrArg Nat.cast (fusionMultiplicity_swap_last _ _ _ (sd (e i)).some)
  have ri : Function.Injective R := by
    have lin := characterRows_linearIndependent ((simpleBasis (C:=C) ℂ).reindex e.symm) χ inj
    simpa only [Module.Basis.reindex_apply,Equiv.symm_symm,simpleBasis_apply,R] using lin.injective
  have diag (a) : R a ⬝ᵥ R a=codegree (χ a) := by
    rw [codegree,←e.sum_comp]; simp [dotProduct,R,sq]
  have nz (a) : codegree (χ a)≠0 := fun h => by
    have pos := (code_real_positive sd (χ a)).1
    simp [h] at pos
  have col := character_weighted_columns u R unit _ diag nz (fun i j ne =>
    symmetric_table_characters_orthogonal N sym (mult i) (mult j) (ri.ne ne)) u
  simpa only [unit,one_div,ite_true] using col

theorem conjugate_pivotal_le (p : PivotalStructure C) (hs : p.IsSpherical) (σ : G) :
    (σ (codegree (pivotalCharacter p))).re ≤ fusionGlobalFPDim (C:=C) ℂ := by
  have sq (i : SimpleClass C) : ((σ (pivotalDimension ℂ p i.rep))^2).re=‖σ (pivotalDimension ℂ p i.rep)‖^2 := by
    have h := Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ i.rep)
    rw [←h,←Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have D : fusionGlobalFPDim (C:=C) ℂ=∑ j : SimpleClass C,(fusionFPDim ℂ j.rep)^2 := by
    unfold fusionGlobalFPDim; congr 1; ext; simp
  simp only [D,codegree,map_sum,map_pow,pivotalCharacter_of,Complex.re_sum,sq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_galois_pivotalDimension_le p σ i) 2

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

theorem quotient_dimension (sd : SelfDualSimples C) (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* ℂ) : ∃ Y : C,
      (pivotalCharacter p) (GrothendieckRing.of Y) = codegree (pivotalCharacter p)/codegree χ := by
  obtain ⟨b,h,_⟩ := exists_transfer_constituent p hs sd χ
  exact ⟨b.1.rep.1,by simpa [codegree] using h⟩

/-- Every formal codegree is fixed by an automorphism fixing the pivotal
character. This realizes the needed field inclusion by central induction. -/
theorem fixed_codegree (sd : SelfDualSimples C) (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* ℂ) (σ : G) (fix : act σ (pivotalCharacter p)=pivotalCharacter p) :
    σ (codegree χ)=codegree χ := by
  obtain ⟨Y,h⟩ := quotient_dimension sd p hs χ
  have val : σ ((pivotalCharacter p) (GrothendieckRing.of Y))=(pivotalCharacter p) (GrothendieckRing.of Y) :=
    DFunLike.congr_fun fix _
  rw [h,map_div₀,←code_act,fix] at val
  have nz : codegree (pivotalCharacter p)≠0 := fun eq =>
    (code_real_positive sd (pivotalCharacter p)).1.ne' (congrArg Complex.re eq)
  apply inv_injective
  apply mul_left_cancel₀ nz
  exact val

/-- The total squared reciprocal codegree mass of distinct characters is
bounded at every Galois conjugate of the spherical structure. -/
theorem family_first_moment (sd : SelfDualSimples C) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : G) {ι : Type*} [Fintype ι] (χ : ι → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    2*(∑ i, (σ (((codegree (χ i))⁻¹)^2)).re) ≤ 1+1/(σ (codegree (pivotalCharacter p))).re := by
  have lower := codegree_atom_mass p hs sd σ χ inj
  have real := (code_real_positive sd (act σ (pivotalCharacter p))).2
  rw [code_act] at real
  have upper := twistOne_first_moment p hs σ (by simpa only [codegree,pivotalCharacter_of] using real.symm)
  simp only [codegree,pivotalCharacter_of] at lower ⊢
  linarith only [lower,upper]

end CatLib.RankFour.Exceptional
