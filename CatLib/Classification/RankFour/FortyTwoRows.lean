/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:01:30 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.IntegralInvolutionModels
public import CatLib.FusionCategory.Center.InducedPartialCharacters

/-! # Characters and low restriction rows for the dimension 42 candidate -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FortyTwo
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter CharacterProjector SelfDualSphericalization
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

abbrev t : FusionTable 4 := fixedInvolutionTable 1 0 2 5
def v : Fin 4 → ℕ := ![1,1,2,6]
def degrees : Fin 4 → ℕ := ![42,7,3,2]
def sizes : Fin 4 → ℕ := ![1,6,14,21]
def chars : Matrix (Fin 4) (Fin 4) ℤ := ![![1,1,2,6],![1,1,2,-1],![1,1,-1,0],![1,-1,0,0]]
def rows : Matrix (Fin 4) (Fin 4) ℕ := ![![1,0,0,0],![1,1,2,0],![1,1,0,2],![1,0,1,3]]

/-- Dimensions and column sums determine every entry of the four low rows. -/
theorem determine_rows (L : Matrix (Fin 4) (Fin 4) ℕ)
    (unit : ∀ j,L j 0=1)
    (dim : ∀ j,∑ i,L j i*v i=sizes j)
    (col : ∀ i,∑ j,L j i=(![4,2,3,5] : Fin 4 → ℕ) i) : L=rows := by
  have d0 := dim 0
  have d1 := dim 1
  have d2 := dim 2
  have d3 := dim 3
  have c1 := col 1
  have c2 := col 2
  have c3 := col 3
  simp [v,sizes,unit,Fin.sum_univ_four,Matrix.cons_val] at d0 d1 d2 d3 c1 c2 c3
  ext j i
  fin_cases j <;> fin_cases i <;> simp [rows,Matrix.cons_val,unit] <;> omega

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Any spherical pivot on the candidate has positive dimensions (1,1,2,6).
The other nonvanishing character has global dimension seven, making the ENO
dimension quotient equal to 1/6. -/
theorem spherical_dims (p : PivotalStructure C) (hs : p.IsSpherical) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (ht : categoryTable ℂ e=t) :
    ∀ i,pivotalDimension ℂ p (e i).rep=(v i:ℂ) := by
  let w (i : Fin 4) := pivotalDimension ℂ p (e i).rep
  have unit : w 0=1 := by
    dsimp [w];rw [hu]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have mul (i j : Fin 4) : w i*w j=∑ l,(categoryTable ℂ e i j l:ℂ)*w l := by
    dsimp only [w]
    simp only [←pivotalCharacter_of,←map_mul,categoryTable_grothendieck_mul ℂ e]
    simp [zsmul_eq_mul]
  have nz : w 3≠0 := simple_quantumDimension_ne_zero (X:=(e 3).rep) ℂ (p.iso.app (e 3).rep)
  have gx := mul 1 3
  have xy := mul 2 3
  have yy := mul 3 3
  simp [ht,t,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,unit] at gx xy yy
  have g : w 1=1 := mul_right_cancel₀ nz (by simpa using gx)
  have x : w 2=2 := xy.resolve_right nz
  have poly : (w 3-6)*(w 3+1)=0 := by rw [g,x] at yy;linear_combination yy
  have y : w 3=6 := by
    rcases mul_eq_zero.mp poly with ok|bad
    · exact sub_eq_zero.mp ok
    have neg : w 3= -1 := by linear_combination bad
    have hfp : (categoryTable ℂ e).DimensionCharacter (fun i => (v i:ℝ)) := by
      constructor
      · intro i;fin_cases i <;> norm_num [v,Matrix.cons_val]
      · intro i j;rw [ht];fin_cases i <;> fin_cases j <;>
          norm_num [t,fixedInvolutionTable,selfDualTable,v,Fin.sum_univ_four,Matrix.cons_val]
    have glob : fusionGlobalFPDim (C:=C) ℂ=42 := by
      rw [←categoryTable_globalFPDim ℂ e,FusionTable.globalFPDim,Fin.sum_univ_four]
      norm_num [hfp.fpDim_eq,v,Matrix.cons_val]
    have eno := spherical_global_dimension_quotient p hs
    rw [←e.sum_comp,Fin.sum_univ_four,glob] at eno
    change IsIntegral ℤ ((w 0^2+w 1^2+w 2^2+w 3^2)/((42:ℝ):ℂ)) at eno
    have rat : IsIntegral ℤ ((1:ℚ)/6) := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by
      norm_num [unit,g,x,neg] at eno ⊢
      exact eno)
    obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
    change (n:ℚ)=1/6 at hn
    have eq : 6*n=1 := by exact_mod_cast (show 6*(n:ℚ)=1 by linarith)
    omega
  change ∀ i,w i=(v i:ℂ)
  intro i
  fin_cases i <;> simp [v,Matrix.cons_val] <;> assumption

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The forced simple summands of the induced unit have dimensions 1, 6, 14, 21. -/
theorem constituents (p : PivotalStructure C) (hs : p.IsSpherical) (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (ht : categoryTable ℂ e=t) :
    ∃ B : Fin 4 ≃ ↥(inducedUnitSupport (C:=C)), ∀ j,pivotalDimension ℂ p (B j).1.rep.1=(sizes j:ℂ) := by
  have mult (j : Fin 4) : ∃ χ : GrothendieckRing C →+* ℂ, ∀ i,χ (GrothendieckRing.of (e i).rep)=(chars j i:ℂ) := by
    apply ModularDimension.character_of_table e (fun i => (chars j i:ℂ))
    · rw [←hu,e.symm_apply_apply]
      fin_cases j <;> norm_num [chars,Matrix.cons_val]
    · intro i k
      rw [ht]
      fin_cases j <;> fin_cases i <;> fin_cases k <;>
        norm_num [t,fixedInvolutionTable,selfDualTable,chars,Fin.sum_univ_four,Matrix.cons_val]
  choose χ char using mult
  have cd j : codegree (χ j)=(degrees j:ℂ) := by
    rw [codegree,←e.sum_comp]
    fin_cases j <;> norm_num [Fin.sum_univ_four,char,chars,degrees,Matrix.cons_val]
  have comm (i j k : SimpleClass C) : fusionMultiplicity ℂ i.rep j.rep k.rep=fusionMultiplicity ℂ j.rep i.rep k.rep :=
    (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd k).some).trans (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  have dist {a b : Fin 4} (ne : a≠b) : ∃ j,chars a j≠chars b j := by
    fin_cases a <;> fin_cases b <;> first | contradiction | decide +kernel
  obtain ⟨B,dim⟩ := InducedUnit.constituents_of_characters p hs comm χ (Fintype.card_congr e)
    (fun _ i => congrArg _ (GrothendieckRing.of_iso (sd i).some.symm)) (fun a b ne => by
      obtain ⟨j,h⟩ := dist ne
      exact ⟨e j,by rw [char,char];exact_mod_cast h⟩) (fun j => by rw [cd];fin_cases j <;> norm_num [degrees,Matrix.cons_val])
  refine ⟨B,fun j => ?_⟩
  rw [dim,←e.sum_comp,Fin.sum_univ_four,cd]
  simp only [spherical_dims p hs e hu ht]
  fin_cases j <;> norm_num [sizes,degrees,v,Matrix.cons_val]

end CatLib.RankFour.FortyTwo
