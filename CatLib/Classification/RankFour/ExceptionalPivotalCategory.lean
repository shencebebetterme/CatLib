/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:06:32 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.ExceptionalCodegrees
public import CatLib.Classification.RankFour.ExceptionalQuadraticBound
public import CatLib.Classification.RankFour.PseudoUnitaryBound
public import CatLib.Classification.RankFour.DualPairDimensionField

/-! # Uniform bound without a pseudo-unitary Galois conjugate -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter CharacterProjector
open Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In the irrational case where no conjugate of the spherical dimension
equals the Perron dimension, the two quadratic character orbits bound the
Perron dimension by 576 (DPP, Lemma 4.1). -/
theorem globalFPDim_lt_576_of_exceptional (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (p : PivotalStructure C) (hs : p.IsSpherical)
    (irr : ¬∃ q : ℚ,fusionGlobalFPDim (C:=C) ℂ=(q:ℝ))
    (exc : ∀ σ : G, σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)≠(fusionGlobalFPDim (C:=C) ℂ:ℂ)) :
    fusionGlobalFPDim (C:=C) ℂ<576 := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let e := (Fintype.equivFinOfCardEq rank).symm
  obtain ⟨f,pos⟩ := exists_positive_grothendieck_character (C:=C)
  let F := Complex.ofRealHom.comp f
  let S := pivotalCharacter p
  have fp : codegree F=(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
    rw [ModularDimension.globalFPDim_of_character f pos]; simp [F,codegree]
  have Sp : codegree S=∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2 := by simp [S,codegree]
  have moving : ∃ τ : G, τ (codegree F)≠codegree F := by
    by_contra! fix
    have alg : IsIntegral ℤ (codegree F) := fp ▸ (DualPairCover.globalFPDim_integral C).map Complex.ofRealHom.toIntAlgHom
    obtain ⟨z,h⟩ := integer_of_fixed_complex alg fix
    apply irr
    refine ⟨z,?_⟩
    rw [fp] at h
    exact_mod_cast h.symm
  obtain ⟨τ,tm⟩ := moving
  have dis (α β : G) : act α F≠act β S := by
    intro eq
    apply exc (β.trans α.symm)
    change α.symm (β _)=_
    rw [←Sp,←fp,←code_act,←eq,code_act,α.symm_apply_apply]
  let χ : Fin 4 → GrothendieckRing C →+* ℂ := ![F,act τ F,S,act τ S]
  have mo : act τ F≠F := fun h => tm ((code_act τ F).symm.trans (congrArg codegree h))
  have ms : act τ S≠S := fun h => tm (fixed_codegree sd p hs F τ h)
  obtain ⟨inj,perms⟩ := paired_orbits F S τ
    (fun v vi => characters_exhaustive (simpleBasis (C:=C) ℂ) v vi (by simpa using rank.symm))
    mo ms dis (fun σ fix eq => tm (by
      rw [←code_act,←eq,code_act]; exact fixed_codegree sd p hs F σ fix))
  let D := (codegree F).re
  let d := (codegree (act τ F)).re
  let H := (codegree S).re
  let h := (codegree (act τ S)).re
  have dF : (D:ℂ)=codegree F := (code_real_positive sd F).2
  have df : (d:ℂ)=codegree (act τ F) := (code_real_positive sd _).2
  have dS : (H:ℂ)=codegree S := (code_real_positive sd _).2
  have ds : (h:ℂ)=codegree (act τ S) := (code_real_positive sd _).2
  have Dp : 0<D := (code_real_positive sd _).1
  have dp : 0<d := (code_real_positive sd _).1
  have Hp : 0<H := (code_real_positive sd _).1
  have hp : 0<h := (code_real_positive sd _).1
  have DF : D=fusionGlobalFPDim (C:=C) ℂ := Complex.ofReal_injective (dF.trans fp)
  have pair (σ : G) :
      (σ (D:ℂ)=(D:ℂ) ∧ σ (d:ℂ)=(d:ℂ) ∧ σ (H:ℂ)=(H:ℂ) ∧ σ (h:ℂ)=(h:ℂ)) ∨
      (σ (D:ℂ)=(d:ℂ) ∧ σ (d:ℂ)=(D:ℂ) ∧ σ (H:ℂ)=(h:ℂ) ∧ σ (h:ℂ)=(H:ℂ)) := by
    rcases perms σ with q|q <;> simp only [dF,df,dS,ds,←code_act,q.1,q.2.1,q.2.2.1,q.2.2.2,and_self,or_true,true_or]
  have all (j : Fin 4) : codegree (χ j)= ![(D:ℂ),(d:ℂ),(H:ℂ),(h:ℂ)] j := by
    fin_cases j <;> first | exact dF.symm | exact df.symm | exact dS.symm | exact ds.symm
  have recip : D⁻¹+d⁻¹+H⁻¹+h⁻¹=1 := by
    have r := sum_reciprocals sd e χ inj
    rw [Fin.sum_univ_four] at r
    simpa only [all,Matrix.cons_val,←Complex.ofReal_inv,←Complex.ofReal_add,←Complex.ofReal_one,
      Complex.ofReal_inj] using r
  have mom (σ : G) : 2*((D⁻¹)^2+(d⁻¹)^2+(H⁻¹)^2+(h⁻¹)^2)≤1+1/(σ (codegree S)).re := by
    have m := family_first_moment sd p hs σ χ inj
    rw [Fin.sum_univ_four] at m
    simp only [all,Matrix.cons_val,map_pow,map_inv₀] at m
    rcases pair σ with q|q <;>
      simp only [q.1,q.2.1,q.2.2.1,q.2.2.2,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_re] at m <;>
      linarith only [m]
  have int (α : G) (X : GrothendieckRing C →+* ℂ) : IsIntegral ℤ (α (codegree S)/codegree X) := by
    obtain ⟨Y,hy⟩ := quotient_dimension sd p hs (act α.symm X)
    have s : IsIntegral ℤ (codegree S/codegree (act α.symm X)) := hy ▸ (by simpa using pivotalDimension_isIntegral ℂ p Y)
    simpa only [AlgHom.restrictScalars_apply,AlgEquiv.coe_toAlgHom,map_div₀,code_act,α.apply_symm_apply] using
      s.map (α.toAlgHom.restrictScalars ℤ)
  have strict (σ : G) : (σ (codegree S)).re<D := by
    apply lt_of_le_of_ne (DF ▸ conjugate_pivotal_le p hs σ)
    intro eq
    apply exc σ
    rw [←Sp,←fp,←dF,←eq,←code_act]
    exact (code_real_positive sd _).2.symm
  let id : G := AlgEquiv.refl
  have sid : id (codegree S)=codegree S := rfl
  have tS : τ (codegree S)=codegree (act τ S) := (code_act ..).symm
  rw [←DF]
  by_cases order : h≤H
  · apply ordered_quadratic_bound Dp dp Hp hp order (strict id) recip (by simpa [id,one_div] using mom id)
    · simpa only [Complex.ofReal_div,dS,dF,sid] using int id F
    · simpa only [Complex.ofReal_div,ds,df,tS] using int τ (act τ F)
    · exact pair
  · apply ordered_quadratic_bound Dp dp hp Hp (le_of_not_ge order) (by simpa only [tS] using strict τ)
    · linarith only [recip]
    · have m := mom τ; rw [tS,one_div] at m; linarith only [m]
    · simpa only [Complex.ofReal_div,ds,dF,tS] using int τ F
    · simpa only [Complex.ofReal_div,dS,df,sid] using int id (act τ F)
    · intro σ
      rcases pair σ with q|q
      · exact Or.inl ⟨q.1,q.2.1,q.2.2.2,q.2.2.1⟩
      · exact Or.inr ⟨q.1,q.2.1,q.2.2.2,q.2.2.1⟩

/-- Every spherical rank-four category with self-dual simples satisfies
the DPP uniform Frobenius–Perron dimension bound. -/
theorem selfDual_globalFPDim_lt_3600 (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (p : PivotalStructure C) (hs : p.IsSpherical) :
    fusionGlobalFPDim (C:=C) ℂ<3600 := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  by_cases rat : ∃ q : ℚ,fusionGlobalFPDim (C:=C) ℂ=(q:ℝ)
  · exact globalFPDim_lt_3600_of_rational sd rank p hs rat
  by_cases pseudo : ∃ σ : G, σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=(fusionGlobalFPDim (C:=C) ℂ:ℂ)
  · obtain ⟨σ,eq⟩ := pseudo
    exact globalFPDim_lt_3600_of_galois_global sd rank p hs σ eq
  · have cut := globalFPDim_lt_576_of_exceptional sd rank p hs rat (fun σ eq => pseudo ⟨σ,eq⟩)
    linarith
end CatLib.RankFour
