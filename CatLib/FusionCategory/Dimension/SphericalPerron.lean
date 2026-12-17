/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:59:44 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Dimension.PositiveCharacter
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.FusionRing.Dimension.SignedCharacter

/-! # Saturation of the Frobenius–Perron bound for spherical dimensions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The spectral dimensions on the actual simple representatives form the
positive multiplicative character in arbitrary rank. -/
theorem fusionFPDim_simple_character :
    (∀ i : SimpleClass C,0<fusionFPDim ℂ i.rep) ∧
      ∀ i j : SimpleClass C,fusionFPDim ℂ i.rep*fusionFPDim ℂ j.rep=
        ∑ k : SimpleClass C,(fusionMultiplicity ℂ i.rep j.rep k.rep:ℝ)*fusionFPDim ℂ k.rep := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨d,hd⟩ := (categoryTable_laws ℂ e).exists_dimensionCharacter
  have eq i : d i=fusionFPDim ℂ (e i).rep := (hd.fpDim_eq i).symm.trans (categoryTable_fpDim ℂ e i)
  constructor
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [←eq]; exact hd.positive _
  · intro i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    rw [←e.sum_comp]
    simpa [eq,categoryTable] using hd.map_mul a b

private theorem spherical_galois_row (p : PivotalStructure C) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let v (i : SimpleClass C) := σ (pivotalDimension ℂ p i.rep)
    v (fusionUnitClass ℂ)=1 ∧
    ∀ i j,v i*v j=∑ k : SimpleClass C,(fusionMultiplicity ℂ i.rep j.rep k.rep : ℂ)*v k := by
  intro v
  constructor
  · change σ (pivotalDimension ℂ p (fusionUnitClass ℂ).rep)=1
    have eq : pivotalDimension ℂ p (fusionUnitClass ℂ).rep=1 :=
      (congrArg (TensorCategory.unitEndEquiv (C:=C) (k:=ℂ)).symm
        (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    rw [eq,map_one]
  · intro i j
    have h := (pivotalDimension_tensor ℂ p i.rep j.rep).symm.trans
      (pivotalDimension_sum_simples ℂ p _)
    simpa [v,fusionMultiplicity] using congrArg σ h

/-- Every embedding of the spherical dimension character is dominated in norm
by the Frobenius–Perron dimensions. -/
theorem norm_galois_pivotalDimension_le (p : PivotalStructure C) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (i : SimpleClass C) : ‖σ (pivotalDimension ℂ p i.rep)‖ ≤ fusionFPDim ℂ i.rep := by
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  obtain ⟨unit,mult⟩ := spherical_galois_row p σ
  obtain ⟨pos,ordinary⟩ := fusionFPDim_simple_character (C:=C)
  apply SignedDimension.norm_le N (fun i j k => (N i j k : ℤ)) _ (fun i j k => by simp) pos ordinary
    (fun i => σ (pivotalDimension ℂ p i.rep)) ⟨fusionUnitClass ℂ,unit.trans_ne one_ne_zero⟩ _ i
  simpa [N] using mult

/-- Equality of global dimensions at an embedding forces equality of all the
individual bounds, including for spherical structures with signed dimensions. -/
theorem norm_galois_pivotalDimension_eq_of_global (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (eq : σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=
      (fusionGlobalFPDim (C:=C) ℂ:ℂ)) (i : SimpleClass C) :
    ‖σ (pivotalDimension ℂ p i.rep)‖=fusionFPDim ℂ i.rep := by
  let v (i : SimpleClass C) := σ (pivotalDimension ℂ p i.rep)
  let d (i : SimpleClass C) := fusionFPDim ℂ i.rep
  have real (j) : ((v j).re:ℂ)=v j := Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ _)
  have sq (j) : ((v j)^2).re=‖v j‖^2 := by
    rw [←real,←Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have sum := congrArg Complex.re eq
  have D : fusionGlobalFPDim (C:=C) ℂ=∑ j,d j^2 := by unfold fusionGlobalFPDim;congr 1;ext; simp
  simp only [map_sum,map_pow,Complex.re_sum,Complex.ofReal_re,D] at sum
  change (∑ j,((v j)^2).re)=∑ j,d j^2 at sum
  simp only [sq] at sum
  have sn (j) : ‖v j‖^2≤d j^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_galois_pivotalDimension_le p σ j) _
  have eq' := (Finset.sum_eq_sum_iff_of_le (fun j _ => sn j)).mp sum i (Finset.mem_univ _)
  exact (sq_eq_sq₀ (norm_nonneg _) (fusionFPDim_simple_character.1 i).le).mp eq'

/-- For a weakly integral spherical category, every simple spherical dimension
has absolute value equal to its Frobenius–Perron dimension. -/
theorem norm_pivotalDimension_eq_of_weaklyIntegral (p : PivotalStructure C) (hs : p.IsSpherical)
    (hw : IsWeaklyIntegralFusion (C:=C) ℂ) (i : SimpleClass C) :
    ‖pivotalDimension ℂ p i.rep‖=fusionFPDim ℂ i.rep := by
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  let d (i : SimpleClass C) := fusionFPDim ℂ i.rep
  let a (i : SimpleClass C) := (pivotalDimension ℂ p i.rep).re
  have real j : (a j:ℂ)=pivotalDimension ℂ p j.rep := Complex.conj_eq_iff_re.mp (sphericalDimension_real p hs _)
  obtain ⟨unit,mult⟩ := spherical_galois_row p (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)
  have au : a (fusionUnitClass ℂ)=1 := by exact_mod_cast (real _).trans unit
  have am i j : a i*a j=∑ k,((N i j k : ℤ) : ℝ)*a k := by
    suffices (a i:ℂ)*(a j:ℂ)=∑ k,((N i j k : ℤ) : ℂ)*(a k:ℂ) by exact_mod_cast this
    simpa [real,N] using mult i j
  have ints j : IsIntegral ℤ (a j:ℂ) := real j ▸ pivotalDimension_isIntegral ℂ p _
  obtain ⟨pos,ordinary⟩ := fusionFPDim_simple_character (C:=C)
  obtain ⟨z,hz⟩ := hw
  have D : fusionGlobalFPDim (C:=C) ℂ=∑ j,d j^2 := by unfold fusionGlobalFPDim;congr 1;ext; simp
  have quot := spherical_global_dimension_quotient p hs
  rw [hz] at quot
  have quotient : IsIntegral ℤ (((∑ j,a j^2)/(z:ℝ):ℝ):ℂ) := by
    simpa [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,real] using quot
  have abs := SignedDimension.abs_eq_of_integral_quotient N (fun i j k => (N i j k:ℤ)) d
    (fun i j k => by simp) pos ordinary a (fusionUnitClass ℂ) au am ints z (D.symm.trans hz) quotient i
  rw [←real,Complex.norm_real,Real.norm_eq_abs]
  exact abs

end CatLib
