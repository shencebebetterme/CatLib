/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:17:40 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FreeInvolutionNorm
public import CatLib.FusionCategory.Center.NumberedInductionGram
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # The spherical character embedding and the four low dimensions of R₂ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter CharacterProjector InducedUnit Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

abbrev table : FusionTable 4 := selfDualTable 1 1 2 2 2 2 2 2 3 3
def δ : ℝ := 3+Real.sqrt 10
def δ' : ℝ := 3-Real.sqrt 10
def values : Fin 4 → ℝ := ![1,δ-1,δ,δ+1]
def sizes : Fin 4 → ℝ := ![1,1+6*δ,2+6*δ,2+6*δ]
def chars : Fin 4 → Fin 4 → ℝ := ![values,![1,δ'-1,δ',δ'+1],![1,0,1,-1],![1,1,-1,0]]
def degrees : Fin 4 → ℝ := ![3+3*δ^2,3+3*δ'^2,3,3]

theorem sq : δ^2=1+6*δ := by dsimp [δ]; linear_combination Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
theorem sq' : δ'^2=1+6*δ' := by dsimp [δ']; linear_combination Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
theorem pair_prod : δ*δ'= -1 := by dsimp [δ,δ']; linear_combination -Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
theorem delta_gt : 6<δ := by dsimp [δ]; linarith only [show (3:ℝ)<Real.sqrt 10 by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg 10]]
theorem delta'_lt : δ'<0 := by dsimp [δ']; linarith only [show (3:ℝ)<Real.sqrt 10 by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg 10]]
theorem delta'_gt : -1<δ' := by dsimp [δ']; linarith only [show Real.sqrt 10< (4:ℝ) by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg 10]]
theorem delta_sum : δ+δ'=6 := by dsimp [δ,δ']; ring

theorem compare {a b c e : ℤ} (eq : (a:ℝ)+b*δ=(c:ℝ)+e*δ) : a=c ∧ b=e := by
  have irr := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (10:ℕ) by norm_num)
  by_cases be : b=e
  · subst e; exact ⟨by exact_mod_cast add_right_cancel eq,rfl⟩
  exfalso
  have nz : (b:ℝ)-e≠0 := sub_ne_zero.mpr (by exact_mod_cast be)
  apply irr
  let q : ℚ := ((c:ℚ)-a)/(b-e)-3
  refine ⟨q,?_⟩
  dsimp [q]; push_cast
  dsimp [δ] at eq
  field_simp [nz]
  linarith only [eq]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem characters (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (tab : categoryTable ℂ e=table) :
    ∃ χ : Fin 4 → GrothendieckRing C →+* ℂ,
      (∀ i j,χ i (GrothendieckRing.of (e j).rep)=(chars i j:ℂ)) ∧ Function.Injective χ ∧
      ∀ i,dualCodegree (χ i)=(degrees i:ℂ) := by
  have mult (j i k : Fin 4) : chars j i*chars j k=∑ l,(categoryTable ℂ e i k l:ℝ)*chars j l := by
    rw [tab]; fin_cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num [chars,values,table,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] <;> nlinarith only [sq,sq']
  choose ξ vv using fun j => ModularDimension.character_of_table e (chars j)
    (by rw [←hu,e.symm_apply_apply];fin_cases j <;> simp [chars,values]) (mult j)
  let χ (j : Fin 4) := Complex.ofRealHom.comp (ξ j)
  have val (i j) : χ i (GrothendieckRing.of (e j).rep)=(chars i j:ℂ) := by simp [χ,vv]
  refine ⟨χ,val,?_,?_⟩
  · intro i j eq
    have y : chars i 2=chars j 2 := Complex.ofReal_injective (by rw [←val,←val,eq])
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [chars,values,Matrix.cons_val] at y <;> linarith only [y,delta_gt,delta'_gt,delta'_lt])
  · intro j
    rw [dualCodegree,←e.sum_comp,Fin.sum_univ_four]
    simp only [character_dual_eq_conjugate,val,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_add]
    apply congrArg ((↑):ℝ→ℂ)
    fin_cases j <;> norm_num [degrees,chars,values,Matrix.cons_val] <;> ring

theorem spherical_embedding (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (tab : categoryTable ℂ e=table) (p : PivotalStructure C) :
    ∃ σ : G,∀ i,σ (pivotalDimension ℂ p (e i).rep)=(values i:ℂ) := by
  obtain ⟨χ,val,inj,_⟩ := characters e hu tab
  obtain ⟨j,eq⟩ := characters_exhaustive (simpleBasis (C:=C) ℂ) χ inj (Fintype.card_congr e) (pivotalCharacter p)
  have row i : pivotalDimension ℂ p (e i).rep=(chars j i:ℂ) := by rw [←pivotalCharacter_of,←eq,val]
  fin_cases j
  · exact ⟨AlgEquiv.refl,row⟩
  · have wat : pivotalDimension ℂ p (e 2).rep=(δ':ℂ) := row 2
    have int : IsIntegral ℤ (δ':ℂ) := wat ▸ pivotalDimension_isIntegral ℂ p (e 2).rep
    obtain ⟨σ,mv⟩ := FreeInvolution.root_conjugate (t:=6) (by decide) (by simpa using sq') int
    have mov : σ (δ':ℂ)=(δ:ℂ) := mv.trans (by exact_mod_cast (show (6:ℝ)-δ'=δ by linarith only [delta_sum]))
    refine ⟨σ,fun i => ?_⟩
    rw [row]; fin_cases i <;> simp [chars,values,Matrix.cons_val,mov]
  · have z : pivotalDimension ℂ p (e 1).rep=0 := by simpa [chars] using row 1
    exact (simple_quantumDimension_ne_zero (X:=(e 1).rep) ℂ (p.iso.app (e 1).rep) z).elim
  · have z : pivotalDimension ℂ p (e 3).rep=0 := by simpa [chars] using row 3
    exact (simple_quantumDimension_ne_zero (X:=(e 3).rep) ℂ (p.iso.app (e 3).rep) z).elim

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

theorem constituents (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (tab : categoryTable ℂ e=table) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : G) (vv : ∀ i,σ (pivotalDimension ℂ p (e i).rep)=(values i:ℂ)) :
    ∃ B : Fin 4 ≃ ↥(inducedUnitSupport (C:=C)), ∀ j,σ (pivotalDimension ℂ p (B j).1.rep.1)=(sizes j:ℂ) := by
  obtain ⟨χ,val,inj,cd⟩ := characters e hu tab
  have distinct i j (ne : i≠j) : ∃ l : SimpleClass C,χ i (GrothendieckRing.of l.rep)≠χ j (GrothendieckRing.of l.rep) := by
    by_contra! all
    apply ne
    apply inj
    have eq : (χ i).toIntLinearMap=(χ j).toIntLinearMap := (simpleBasis (C:=C) ℂ).ext (by simpa using all)
    exact RingHom.ext fun z => DFunLike.congr_fun eq z
  obtain ⟨B,ev⟩ := character_constituents_at p hs σ χ distinct (fun i => by
    rw [cd]; apply Complex.ofReal_ne_zero.mpr; fin_cases i <;> dsimp [degrees] <;> positivity)
  have comm (i j k : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep k.rep=fusionMultiplicity ℂ j.rep i.rep k.rep :=
    (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd k).some).trans (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  let T := Equiv.ofBijective B ((Fintype.bijective_iff_injective_and_card B).mpr
    ⟨B.injective,by rw [Fintype.card_coe,(InducedUnit.multiplicities p comm).1];exact Fintype.card_congr e⟩)
  have G : σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=((3+3*δ^2:ℝ):ℂ) := by
    rw [←e.sum_comp,Fin.sum_univ_four]
    simp [vv,values,Matrix.cons_val]; ring
  refine ⟨T,fun j => ?_⟩
  change σ (pivotalDimension ℂ p (B j).1.rep.1)=_
  rw [ev,G,cd,←Complex.ofReal_div]
  apply congrArg ((↑):ℝ→ℂ)
  fin_cases j
  · dsimp [degrees,sizes]; exact div_self (by positivity)
  · dsimp [degrees,sizes]
    apply (div_eq_iff (by positivity : 3+3*δ'^2≠0)).mpr
    rw [←sq]
    linear_combination -3*(δ*δ'-1)*pair_prod
  · dsimp [degrees,sizes]; linarith only [sq]
  · dsimp [degrees,sizes]; linarith only [sq]

end CatLib.RankFour.RTwo
