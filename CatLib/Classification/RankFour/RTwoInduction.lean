/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:18:52 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.RTwoSpectrum
public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure

/-! # Restriction rows and the exact twist traces for R₂ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter CharacterProjector InducedUnit Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

def rowDim (r : Fin 4 → ℕ) : ℝ := ∑ i,(r i:ℝ)*values i

/-- The complete restriction matrix and its twist data at a positive
embedding of R₂. The degree of a central simple is the dimension of its
restriction. -/
structure InductionData (I : Type*) [Fintype I] [DecidableEq I] where
  U : Finset I
  B : Fin 4 ≃ ↥U
  c : I → Fin 4 → ℕ
  unit : ∀ b,c b 0=if b∈U then 1 else 0
  dim : ∀ j,rowDim (c (B j).1)=sizes j
  gram : ∀ i j,(∑ b,c b i*c b j)=∑ l,∑ k,table i l k*table l j k
  z : I → ℂ
  torsion : ∀ b,IsOfFinOrder (z b)
  one : ∀ b∈U,z b=1
  first : ∀ i : Fin 4,i≠0 → (∑ b,(c b i:ℂ)*(rowDim (c b):ℂ)*z b)=0
  second : ∃ ε : ℤ,(∑ b,(c b 1:ℂ)*(rowDim (c b):ℂ)*(z b)^2)=ε*(3+3*(δ:ℂ)^2)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

theorem induction_data (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (tab : categoryTable ℂ e=table) (p : PivotalStructure C) (hs : p.IsSpherical) :
    Nonempty (InductionData (SimpleClass (Center C))) := by
  classical
  obtain ⟨σ,val⟩ := spherical_embedding e hu tab p
  obtain ⟨B,sizesB⟩ := constituents sd e hu tab p hs σ val
  let c (b : SimpleClass (Center C)) (i : Fin 4) := restrictionCoeff ℂ (Center.forget C) (e i) b
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  let I := (inductionAdjunction (C:=C) ℂ).1
  have v (b : SimpleClass (Center C)) : σ (pivotalDimension ℂ p b.rep.1)=(rowDim (c b):ℂ) := by
    rw [pivotalDimension_sum_simples ℂ p b.rep.1,←e.sum_comp]
    simp only [rowDim,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,map_sum,map_mul,map_natCast,val]
    rfl
  have trace (i : Fin 4) (k : ℕ) :
      ∑ b,(c b i:ℂ)*(rowDim (c b):ℂ)*(z b)^k=σ (RankThree.inductionTwistTrace r (e i) k) := by
    have spec := ribbonTrace_twist_pow ℂ r (I.obj (e i).rep) k
    have coef (b : SimpleClass (Center C)) : Module.finrank ℂ (b.rep ⟶ I.obj (e i).rep)=c b i :=
      adjoint_multiplicity ℂ (inductionAdjunction (C:=C) ℂ).2 (e i) b
    change RankThree.inductionTwistTrace r (e i) k=_ at spec
    simp_rw [coef,centerDimension_eq_pivotalDimension p r ht] at spec
    rw [spec,map_sum]
    exact Finset.sum_congr rfl fun b _ => by simp [map_mul,map_pow,v,z];ring
  have comm (i j k : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep k.rep=fusionMultiplicity ℂ j.rep i.rep k.rep :=
    (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd k).some).trans (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  refine ⟨⟨inducedUnitSupport,B,c,?_,?_,?_,z,?_,?_,?_,?_⟩⟩
  · intro b
    have adj := adjoint_multiplicity ℂ (inductionAdjunction (C:=C) ℂ).2 (e 0) b
    change _=c b 0 at adj
    rw [←adj,hu]
    let iso := I.mapIso (fusionUnitClassRepIso (C:=C) ℂ)
    exact ((Linear.homCongr ℂ (Iso.refl b.rep) iso).finrank_eq).trans ((InducedUnit.multiplicities p comm).2 b)
  · intro j; exact Complex.ofReal_injective ((v (B j).1).symm.trans (sizesB j))
  · intro i j; simpa only [c,tab] using induction_gram_numbered e i j
  · intro b
    obtain ⟨k,pos,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,by simp only [z,←map_pow,h,map_one]⟩
  · intro b hb; simp [z,inducedUnitSupport_twist p r ht b hb]
  · intro i hi
    have t := induction_twistTrace_zero_of_hom_zero p hs r ht (e i).rep (by
      intro f
      by_contra hf
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      have : IsIso f := (isIso_iff_nonzero f).mpr hf
      have he : e i=fusionUnitClass ℂ := by
        simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩
      exact hi (e.injective (he.trans hu.symm)))
    have zero : RankThree.inductionTwistTrace r (e i) 1=0 := by
      have h := (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=Center C)).symm t).trans (map_zero _)
      simp only [RankThree.inductionTwistTrace,pow_one]
      exact h
    simpa only [pow_one,zero,map_zero] using trace i 1
  · obtain ⟨eps,epsval⟩ : ∃ eps : ℤ,σ (secondIndicator p (e 1).rep)=(eps:ℂ) := by
      rcases secondIndicator_simple p (e 1).rep with h|h|h
      · exact ⟨0,by simp [h]⟩
      · exact ⟨1,by simp [h]⟩
      · exact ⟨-1,by simp [h]⟩
    have G : σ (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)=3+3*(δ:ℂ)^2 := by
      rw [←e.sum_comp,Fin.sum_univ_four]; simp [val,values];ring
    refine ⟨eps,(trace 1 2).trans ?_⟩
    have sqtr : RankThree.inductionTwistTrace r (e 1) 2=_ := induction_twistSquare_trace p hs r ht (e 1).rep
    rw [sqtr,map_mul,epsval,G,mul_comm]

end CatLib.RankFour.RTwo
