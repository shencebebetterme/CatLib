/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:25:34 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.RTwoSpectrum
public import CatLib.Classification.RankFour.PivotalCharacterMoments
public import CatLib.FusionCategory.Indicators.FourthIndicatorBound

/-! # Exclusion of the last quadratic candidate in rank four -/

@[expose] public section
namespace CatLib.RankFour.RTwo
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter InducedUnit
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The fourth-indicator bound on the low part of induction of `X` contradicts
its required restriction multiplicities (v2, Example 4.7). -/
theorem excluded (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) : categoryTable ℂ e≠table := by
  intro tab
  classical
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨σ,val⟩ := spherical_embedding e hu tab p
  let d (i : SimpleClass C) := values (e.symm i)
  have de (j) : d (e j)=values j := by simp [d]
  have v (i : SimpleClass C) : σ (pivotalDimension ℂ p i.rep)=(d i:ℂ) := by
    simpa [d] using val (e.symm i)
  have positive (j) : 0≤d j := by
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [de]; fin_cases k <;> norm_num [values] <;> linarith [delta_gt]
  let U := inducedUnitSupport (C:=C)
  obtain ⟨B,sizesB⟩ := constituents sd e hu tab p hs σ val
  let c (b : SimpleClass (Center C)) (i : Fin 4) := restrictionCoeff ℂ (Center.forget C) (e i) b
  have size (j) : restrictedDimension d (B j).1 = sizes j :=
    Complex.ofReal_injective ((restrictedDimension_eq p σ v (B j).1).symm.trans (sizesB j))
  have unit (b) : c b 0 = if b∈U then 1 else 0 := by
    have adj := adjoint_multiplicity ℂ (inductionAdjunction (C:=C) ℂ).2 (e 0) b
    change _=c b 0 at adj
    rw [←adj,hu]
    let iso := (inductionAdjunction (C:=C) ℂ).1.mapIso (fusionUnitClassRepIso (C:=C) ℂ)
    apply ((Linear.homCongr ℂ (Iso.refl b.rep) iso).finrank_eq).trans
    apply (InducedUnit.multiplicities p _).2
    intro i j k
    exact (fusionMultiplicity_swap_last _ _ _ (sd i).some).trans
      ((fusionMultiplicity_swap_outer _ _ _ (sd k).some).trans (fusionMultiplicity_swap_last _ _ _ (sd j).some))
  let L (j i : Fin 4) : ℤ := c (B j).1 i
  have coord (j) : 1-L j 1+L j 3=(![1,1,2,2] : Fin 4 → ℤ) j ∧
      L j 1+L j 2+L j 3=(![0,6,6,6] : Fin 4 → ℤ) j := by
    apply compare
    have dj : (∑ i, (c (B j).1 i:ℝ)*values i)=sizes j := by
      have h := size j
      rw [restrictedDimension,←e.sum_comp] at h
      simpa only [de,c] using h
    have u : c (B j).1 0=1 := by rw [unit,ite_eq_left (B j).2]
    simp only [Fin.sum_univ_four,values,Matrix.cons_val,u,Nat.cast_one,mul_one] at dj
    fin_cases j <;> simp [sizes,Matrix.cons_val] at dj ⊢ <;> dsimp [L] <;> push_cast <;> linarith only [dj]
  have col : (∑ j,L j 1)=5 := by
    have gram := induction_gram_numbered e 0 1
    have prod (b) : c b 0*c b 1=if b∈U then c b 1 else 0 := by rw [unit]; split_ifs <;> simp
    change (∑ b,c b 0*c b 1)=_ at gram
    simp only [prod,←Finset.sum_filter,show Finset.univ.filter (· ∈ U)=U by ext;simp,tab] at gram
    rw [Finset.sum_subtype U (fun _ => Iff.rfl),←B.sum_comp] at gram
    have total : (∑ j,c (B j).1 1)=5 := gram.trans (by decide +kernel)
    dsimp only [L]; exact_mod_cast total
  let w (b : SimpleClass (Center C)) := (c b 1:ℝ)*restrictedDimension d b
  have low : 7+30*δ ≤ ∑ b∈inducedUnitSupport (C:=C),w b := by
    rw [Finset.sum_subtype U (fun _ => Iff.rfl),←B.sum_comp]
    have h₀ := (coord 0).2
    have h₁ := coord 1
    have nn (i j) : 0≤L i j := Nat.cast_nonneg _
    norm_num [Matrix.cons_val,Fin.sum_univ_four] at h₀ h₁ col
    have z : L 0 1=0 := by linarith [nn 0 1,nn 0 2,nn 0 3]
    have bound : L 1 1≤3 := by linarith [nn 1 2,h₁.1,h₁.2]
    have sum : (L 1 1:ℝ)+L 2 1+L 3 1=5 := by exact_mod_cast (show L 1 1+L 2 1+L 3 1=5 by omega)
    have wj (j) : w (B j).1=(L j 1:ℝ)*sizes j := by simp [w,L,size]
    rw [Fin.sum_univ_four]; simp only [wj,sizes,Matrix.cons_val,z,Int.cast_zero,zero_mul,zero_add]
    nlinarith only [sum,congrArg (fun t : ℝ => t*δ) sum,show (L 1 1:ℝ)≤3 by exact_mod_cast bound]
  have G : (∑ j,d j^2)=3+3*δ^2 := by
    rw [←e.sum_comp,Fin.sum_univ_four]; simp [de,values]; ring
  have a : fusionMultiplicity ℂ (e 1).rep (e 1).rep (e 1).rep=1 :=
    congrFun (congrFun (congrFun tab 1) 1) 1
  have ne : e 1≠fusionUnitClass ℂ := by rw [←hu]; exact e.injective.ne (by decide)
  have h := inducedSimple_fourth_bound p hs σ v positive (e 1) ne
  simp only [finrank_selfDual_triple sd,a,ite_eq_left (sd (e 1)),G,de] at h
  simp only [Nat.cast_one,show values 1=δ-1 from rfl] at h
  change 32*(∑ b∈inducedUnitSupport (C:=C),w b)≤(3+3*δ^2)*(7*(δ-1)+(⌊(10*(δ-1)+71*1+30*(1:ℝ))/9⌋:ℤ)) at h
  have low32 := mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ)≤32)
  have ub : δ<31/5 := by
    dsimp only [δ]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg 10]
  have fl : ⌊(10*(δ-1)+71*1+30*(1:ℝ))/9⌋≤16 := Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
  have estimate := mul_le_mul_of_nonneg_left (add_le_add_right (show (⌊(10*(δ-1)+71*1+30*(1:ℝ))/9⌋:ℝ)≤16 by exact_mod_cast fl) (7*(δ-1))) (show 0≤3+3*δ^2 by positivity)
  nlinarith only [low32.trans (h.trans estimate),sq,congrArg (fun y : ℝ => δ*y) sq]

/-- The R₂ tuple cannot occur in a self-dual spherical census. -/
theorem read_ne (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    Parameters.read (ordinaryTensor e)≠⟨1,1,2,2,2,2,2,2,3,3⟩ := by
  intro h
  apply excluded sd e hu p hs
  have T := read_ordinaryTensor sd e hu
  rw [h] at T
  funext i j k
  have eq := congrFun (congrFun (congrFun T i) j) k
  have hCast : (table i j k:ℤ)=(⟨1,1,2,2,2,2,2,2,3,3⟩:Parameters).tensor i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have hZ : (categoryTable ℂ e i j k:ℤ)=(table i j k:ℤ) := eq.symm.trans hCast.symm
  exact_mod_cast hZ

end CatLib.RankFour.RTwo
