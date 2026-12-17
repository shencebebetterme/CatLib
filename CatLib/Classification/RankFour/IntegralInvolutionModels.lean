/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:49:41 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.InvolutionModels
public import CatLib.Classification.RankFour.IntegralInvolution
public import CatLib.FusionCategory.Sphericalization.WeaklyIntegralCodegree

/-! # Integral restrictions on rank-four categories with an invertible involution -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib.SelfDualSphericalization
open scoped Classical Matrix
namespace CatLib.RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem positive_numbered_dimensions (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) :
    ∃ v, (categoryTable ℂ e).DimensionCharacter v ∧ v 0 = 1 := by
  obtain ⟨v,hv⟩ := (categoryTable_laws ℂ e).exists_dimensionCharacter
  refine ⟨v,hv,?_⟩
  have h := hv.map_mul 0 0
  have ls := (categoryTable_laws ℂ e).leftUnit
  rw [← hu,e.symm_apply_apply] at ls
  simp [ls] at h
  exact (mul_eq_right₀ (hv.positive 0).ne').mp h

/-- In a weakly integral category the free involution can only give the
Klein four group ring. The quadratic dimension relation forces the common
dimension of the two exchanged simples to be one. -/
theorem free_weaklyIntegral_listed (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    {a b : ℕ} (ht : categoryTable ℂ e = freeInvolutionTable a b)
    (hw : IsWeaklyIntegralFusion (C := C) ℂ) : Model.kleinFour.Represents C := by
  obtain ⟨v,hv,unit⟩ := positive_numbered_dimensions e hu
  have gp := hv.map_mul 1 1
  have xy := hv.map_mul 1 2
  have xx := hv.map_mul 2 2
  simp [ht,freeInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,unit] at gp xy xx
  have g : v 1 = 1 := by nlinarith [hv.positive 1]
  rw [g,one_mul] at xy
  rw [← xy] at xx
  obtain ⟨n,hn,eq⟩ := hw.simple_fpDim_sqrt ℂ (e 2).rep
  rw [← categoryTable_fpDim ℂ e 2,hv.fpDim_eq] at eq
  have nreal : v 2 ^ 2 = (n : ℝ) := eq ▸ Real.sq_sqrt (Nat.cast_nonneg n)
  have lin : (n:ℝ) - 1 = ((a+b:ℕ):ℝ)*v 2 := by push_cast; nlinarith only [xx,nreal]
  have eqn : n^2+1 = n*(2+(a+b)^2) := by
    have sq := congrArg (·^2) lin
    rw [mul_pow,nreal] at sq
    exact_mod_cast (show (n:ℝ)^2+1=n*(2+((a+b:ℕ):ℝ)^2) from by nlinarith only [sq])
  have dvd : n ∣ 1 := (Nat.dvd_add_iff_right (dvd_pow_self n (by decide : 2≠0))).mpr
    (eqn ▸ dvd_mul_right _ _)
  have n1 := Nat.dvd_one.mp dvd
  have v1 : v 2 = 1 := by simpa [n1] using eq
  rw [v1] at xx
  norm_num at xx
  have zero : a+b=0 := by exact_mod_cast (show (a:ℝ)+(b:ℝ)=0 by linarith only [xx])
  obtain rfl : a=0 := by omega
  obtain rfl : b=0 := by omega
  apply (Model.kleinFour.represents_iff e).mpr
  rw [ht]
  exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩

private theorem fixed_codegree_two (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    {a b c d : ℕ} (ht : categoryTable ℂ e = fixedInvolutionTable a b c d) :
    ∃ χ : GrothendieckRing C →+* ℂ, CharacterProjector.codegree χ = 2 := by
  let v : Fin 4 → ℂ := ![1,-1,0,0]
  obtain ⟨χ,row⟩ := ModularDimension.character_of_table e v
    (by rw [← hu,e.symm_apply_apply];exact one_ne_zero) (by
      intro i j
      rw [ht]
      fin_cases i <;> fin_cases j <;>
        simp [v,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val])
  refine ⟨χ,?_⟩
  rw [CharacterProjector.codegree, ← e.sum_comp]
  norm_num [row,v,Fin.sum_univ_four,Matrix.cons_val]

/-- If the fixed-action table is integral, it is the dihedral Table 1 ring
or the table of dimension 42 with simple dimensions 1, 1, 2, 6. -/
theorem fixed_integral_candidates (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) {a b c d : ℕ}
    (ht : categoryTable ℂ e = fixedInvolutionTable a b c d) (hi : IsIntegralFusion (C:=C) ℂ) :
    Model.repD10.Represents C ∨ (fixedInvolutionTable 1 0 2 5).Isomorphic (categoryTable ℂ e) := by
  obtain ⟨v,hv,unit⟩ := positive_numbered_dimensions e hu
  have gp := hv.map_mul 1 1
  have xx := hv.map_mul 2 2
  have xy := hv.map_mul 2 3
  have yy := hv.map_mul 3 3
  simp [ht,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,unit] at gp xx xy yy
  have g : v 1=1 := by nlinarith [hv.positive 1]
  rw [g] at xx yy
  have nat (j) : ∃ n : ℕ, v j = n := by
    obtain ⟨z,hz⟩ := hi (e j).rep
    rw [← categoryTable_fpDim ℂ e j,hv.fpDim_eq] at hz
    have pos : (0:ℝ)<z := hz ▸ hv.positive j
    have pz : 0≤z := by exact_mod_cast pos.le
    exact ⟨z.toNat,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg pz).symm)⟩
  obtain ⟨x,hx⟩ := nat 2
  obtain ⟨y,hy⟩ := nat 3
  rw [hx,hy] at xx xy yy
  have first : x^2=2+a*x+b*y := by exact_mod_cast (by nlinarith only [xx] : (x:ℝ)^2=2+a*x+b*y)
  have mixed : x*y=b*x+c*y := by exact_mod_cast xy
  have last : y^2=2+c*x+d*y := by exact_mod_cast (by nlinarith only [yy] : (y:ℝ)^2=2+c*x+d*y)
  have xpos : 2≤x := by by_contra! small;interval_cases x <;> simp at first <;> omega
  have ypos : 2≤y := by by_contra! small;interval_cases y <;> simp at last <;> omega
  have total : fusionGlobalFPDim (C:=C) ℂ = ((2+x^2+y^2 : ℕ):ℝ) := by
    rw [← categoryTable_globalFPDim ℂ e, FusionTable.globalFPDim,Fin.sum_univ_four]
    simp [hv.fpDim_eq,unit,g,hx,hy]
    ring
  obtain ⟨χ,code⟩ := fixed_codegree_two e hu ht
  have div := fpDim_div_codegree_isIntegral_of_weaklyIntegral sd (hi.isWeaklyIntegral ℂ) χ
    (by rw [code];norm_num)
  rw [code,total] at div
  let N := 2+x^2+y^2
  have rat : IsIntegral ℤ ((N:ℚ)/2) := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by
    simpa [N] using div)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  change (m:ℚ) = (N:ℚ)/2 at hm
  have eq : (N:ℚ)=2*m := by linarith
  have ed : (2:ℤ) ∣ (N:ℤ) := ⟨m,by exact_mod_cast eq⟩
  have even : 2∣N := by exact_mod_cast ed
  rcases fixed_integral_dimensions xpos ypos first mixed last even with
    ⟨_,_,rfl,rfl,rfl,rfl⟩ | ⟨_,_,rfl,rfl,rfl,rfl⟩ | ⟨_,_,rfl,rfl,rfl,rfl⟩
  · left
    apply (Model.repD10.represents_iff e).mpr
    rw [ht]
    exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  · right
    rw [ht]
    exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  · right
    rw [ht]
    refine ⟨Equiv.swap 2 3, ?_⟩
    decide +kernel

end CatLib.RankFour
