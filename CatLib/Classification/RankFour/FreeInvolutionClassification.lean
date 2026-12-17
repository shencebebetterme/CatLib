/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:13:49 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FreeInvolutionPivotal
public import CatLib.Classification.RankFour.InvolutionModels

/-! # Classification when the involution interchanges the other two simples -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FreeInvolution
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter CharacterProjector Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

/-- For a+b≥6 the third twist-moment estimate contradicts positivity. -/
private theorem sum_lt_six {u v : ℝ} (bound :
    36*mass (root u)*(∑ i, (degrees u v i)⁻¹^2)≤
      10*mass (root u)+16+8*(2+2*root u)+2*(1+u*root u)) : u<6 := by
  by_contra! large
  let d := root u
  have pos := root_pos u
  have large' : 6<d := by linarith only [large,other_neg u]
  have sum : (∑ i, (degrees u v i)⁻¹^2)=1/2-1/(2*(u^2+4))-1/(2*(v^2+4)) := by
    rw [Fin.sum_univ_four]
    dsimp [degrees]
    linarith only [(masses (root_square u)).2,(masses (root_square v)).2]
  have upperu : 1/(2*(u^2+4))≤1/80 := one_div_le_one_div_of_le (by norm_num) (by
    nlinarith only [sq_le_sq₀ (by norm_num : (0:ℝ)≤6) (by linarith only [large]) |>.mpr large])
  have upperv : 1/(2*(v^2+4))≤1/8 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [sq_nonneg v])
  have low : 13≤36*(∑ i,(degrees u v i)⁻¹^2) := by linarith only [sum,upperu,upperv]
  have lhs := mul_le_mul_of_nonneg_left low (mass_pos d).le
  change 36*mass d*(∑ i,(degrees u v i)⁻¹^2)≤10*mass d+16+8*(2+2*d)+2*(1+u*d) at bound
  have sq : d^2=1+u*d := root_square u
  dsimp [mass] at bound lhs
  nlinarith only [lhs,bound,sq,mul_pos (sub_pos.mpr large') (show 0<d+2 by linarith only [large'])]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem positive_parameters (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (tab : categoryTable ℂ e=freeInvolutionTable a b) : (a=1 ∧ b=1) ∨ (a=2 ∧ b=2) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let u := (a:ℝ)+b
  let v := (a:ℝ)-b
  let d := root u
  obtain ⟨divi,σ,val⟩ := pivotal_embedding sd e hu p hs ap bp tab
  obtain ⟨χ,inj,ev⟩ := characters e hu tab
  have inj' : Function.Injective (fun j => act σ.symm (χ j)) := (act_inj σ.symm).comp inj
  have atom := codegree_atom_mass p hs sd σ (fun j => act σ.symm (χ j)) inj'
  simp only [code_act,map_pow,map_inv₀,σ.apply_symm_apply,ev,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_re] at atom
  have bound := (spherical_short_indicator_bounds p hs σ).2
  let r := ribbonCenterOfSpherical ℂ p hs
  let A := ∑ j : SimpleClass (Center C),if twistScalar ℂ r j=1 then (σ (centerWeight p j)).re else 0
  have Gval : (σ (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)).re=mass d := by
    rw [←e.sum_comp,Fin.sum_univ_four]
    simp [val,d,mass,u,Matrix.cons_val,←Complex.ofReal_pow]; ring
  have norm (j : Fin 4) : ‖σ (pivotalDimension ℂ p (e j).rep)‖= ![1,1,d,d] j := by
    rw [val]; fin_cases j <;> simp [Matrix.cons_val,d,u,abs_of_pos (root_pos _)]
  have Sval : (∑ j : SimpleClass C,‖σ (pivotalDimension ℂ p j.rep)‖)=2+2*d := by
    rw [←e.sum_comp,Fin.sum_univ_four]; simp [norm]; ring
  have Aval : (∑ j : SimpleClass C,‖σ (pivotalDimension ℂ p j.rep)‖*
      Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (j.repᘁ:C) 3))=1+u*d := by
    have coef (i : Fin 4) : fusionMultiplicity ℂ (e i).rep (e i).rep (e i).rep=freeInvolutionTable a b i i i :=
      congrFun (congrFun (congrFun tab i) i) i
    rw [←e.sum_comp,Fin.sum_univ_four]; simp [norm,finrank_selfDual_triple sd,coef,freeInvolutionTable,selfDualTable,u]; ring
  rw [Gval,Sval,Aval] at bound
  change (∑ i,(degrees u v i)⁻¹^2)≤A at atom
  change 36*mass d*A≤_ at bound
  have cutoff := sum_lt_six ((mul_le_mul_of_nonneg_left atom (show 0≤36*mass d by exact mul_nonneg (by norm_num) (mass_pos _).le)).trans bound)
  change (a:ℝ)+b<6 at cutoff
  have na : a+b<6 := by exact_mod_cast cutoff
  have ah : a≤4 := by omega
  have bh : b≤4 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at *

/-- Every actual category with the free-involution multiplication rules
is one of the four indicated Table 1 models. -/
theorem classification (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {a b : ℕ}
    (tab : categoryTable ℂ e=freeInvolutionTable a b) : ∃ M : Model,M.Represents C := by
  by_cases zero : a=0 ∨ b=0
  · rcases free_one_sided_listed e hu tab zero with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  rcases positive_parameters sd e hu p hs (by omega) (by omega) tab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.adjointSU2Level6,(Model.adjointSU2Level6.represents_iff e).mpr ⟨Equiv.refl _,fun i j k => by rw [tab]; rfl⟩⟩
  · exact ⟨.evenPart2D2,(Model.evenPart2D2.represents_iff e).mpr ⟨Equiv.refl _,fun i j k => by rw [tab]; rfl⟩⟩

end CatLib.RankFour.FreeInvolution
