/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:12:38 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FreeInvolutionNorm

/-! # A positive Galois conjugate of the free-involution dimension row -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FreeInvolution
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter CharacterProjector Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The norm of the quotient by each of a pair of codegrees forces the
positive sign on the invertible. It also gives divisibility of the two
quadratic discriminants for the surviving dimension row. -/
theorem pivotal_embedding (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (tab : categoryTable ℂ e=freeInvolutionTable a b) :
    ((a:ℤ)-b)^2+4 ∣ ((a:ℤ)+b)^2+4 ∧
    ∃ σ : G,∀ i, σ (pivotalDimension ℂ p (e i).rep)=
      ![1,1,(root ((a:ℝ)+b):ℂ),(root ((a:ℝ)+b):ℂ)] i := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let u : ℤ := a+b
  let v : ℤ := (a:ℤ)-b
  let z (i : Fin 4) := pivotalDimension ℂ p (e i).rep
  let r := (z 2).re
  let g := (z 1).re
  have real (i) : ((z i).re:ℂ)=z i := Complex.conj_eq_iff_re.mp (sphericalDimension_real p hs _)
  have unit : z 0=1 := by dsimp [z];rw [hu];exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have mult (i j) : z i*z j=∑ k,(freeInvolutionTable a b i j k:ℂ)*z k := by
    dsimp only [z]; simp only [←pivotalCharacter_of,←map_mul,categoryTable_grothendieck_mul ℂ e,tab]; simp [zsmul_eq_mul]
  have gg : g*g=1 := by
    have h := mult 1 1
    norm_num [freeInvolutionTable,selfDualTable,Fin.sum_univ_four,unit] at h
    exact_mod_cast (by simpa only [g,Complex.ofReal_mul,Complex.ofReal_one,real] using h : ((g*g:ℝ):ℂ)=((1:ℝ):ℂ))
  have y : z 3=(r:ℂ)*(g:ℂ) := by
    have h := mult 1 2
    norm_num [freeInvolutionTable,selfDualTable,Fin.sum_univ_four] at h
    simpa only [r,g,real,mul_comm] using h.symm
  have rr : r^2=1+((a:ℝ)+b*g)*r := by
    have h := mult 2 2
    norm_num [freeInvolutionTable,selfDualTable,Fin.sum_univ_four,unit,y] at h
    have t : (r:ℂ)*(r:ℂ)=1+(a:ℂ)*(r:ℂ)+(b:ℂ)*((r:ℂ)*(g:ℂ)) := by
      simpa only [r,real,add_assoc] using h
    exact_mod_cast (show (r:ℂ)^2=1+((a:ℂ)+b*(g:ℂ))*(r:ℂ) by linear_combination t)
  have integ : IsIntegral ℤ (r:ℂ) := (real 2).symm ▸ pivotalDimension_isIntegral ℂ p (e 2).rep
  have dim : codegree (pivotalCharacter p)=(mass r:ℂ) := by
    rw [codegree,←e.sum_comp,Fin.sum_univ_four]
    simp only [pivotalCharacter_of]
    change (z 0)^2+(z 1)^2+(z 2)^2+(z 3)^2=_
    rw [unit,←real 1,←real 2,y]
    change (1:ℂ)^2+(g:ℂ)^2+(r:ℂ)^2+((r:ℂ)*(g:ℂ))^2=_
    have gs : (g:ℂ)^2=1 := by exact_mod_cast (by nlinarith only [gg] : g^2=1)
    simp [mass,mul_pow,gs]; ring
  obtain ⟨χ,_,code⟩ := characters e hu tab
  have q (i) : IsIntegral ℤ ((mass r/degrees (u:ℝ) (v:ℝ) i:ℝ):ℂ) := by
    obtain ⟨Y,h⟩ := quotient_dimension sd p hs (χ i)
    have k := pivotalDimension_isIntegral ℂ p Y
    rw [pivotalCharacter_of,dim,code] at h
    simpa [u,v,h] using k
  have gsign : g=1 ∨ g= -1 := by simpa only [←sq,sq_eq_one_iff] using gg
  rcases gsign with one|minus
  · have sqr : r^2=1+(u:ℝ)*r := by simpa [u,one] using rr
    refine ⟨discriminant_divides sqr integ (q 2) (q 3),?_⟩
    have up : 0<u := by dsimp [u]; omega
    obtain ⟨σ,ev⟩ := positive_embedding up.ne' sqr integ
    refine ⟨σ,fun i => ?_⟩
    change σ (z i)=_
    have g1 : z 1=1 := by rw [←real 1]; change (g:ℂ)=1; exact_mod_cast one
    have r2 : z 2=(r:ℂ) := (real 2).symm
    fin_cases i <;> simp [Matrix.cons_val,unit,g1,r2,y,one,ev,u]
  · have sqr : r^2=1+(v:ℝ)*r := by simpa [v,minus,sub_eq_add_neg] using rr
    have divi := discriminant_divides sqr integ (q 0) (q 1)
    have low := Int.le_of_dvd (show 0<v^2+4 by positivity) divi
    dsimp [u,v] at low
    nlinarith only [low,mul_pos (by exact_mod_cast ap : (0:ℤ)<a) (by exact_mod_cast bp : (0:ℤ)<b)]

end CatLib.RankFour.FreeInvolution
