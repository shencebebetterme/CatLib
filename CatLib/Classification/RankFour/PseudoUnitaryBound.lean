/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:57:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.PivotalLargeTable
public import CatLib.Classification.RankFour.PivotalCharacterMoments
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Dimension.SphericalPerron

/-! # The rank-four self-dual pseudo-unitary dimension bound -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization
open CatLib.FusionCenter
open scoped Classical
attribute [local instance] centerRigid

/-- Fix the unit and put three real values into the order used by the moment bounds. -/
theorem order_nonunit_three (d : Fin 4 → ℝ) :
    ∃ s : Equiv.Perm (Fin 4), s 0=0 ∧ d (s 2)≤d (s 3) ∧ d (s 3)≤d (s 1) := by
  rcases le_total (d 1) (d 2) with xy | yx
  · rcases le_total (d 2) (d 3) with yz | zy
    · exact ⟨Equiv.ofBijective ![0,3,1,2] (by decide),rfl,xy,yz⟩
    · rcases le_total (d 1) (d 3) with xz | zx
      · exact ⟨Equiv.ofBijective ![0,2,1,3] (by decide),rfl,xz,zy⟩
      · exact ⟨Equiv.ofBijective ![0,2,3,1] (by decide),rfl,zx,xy⟩
  · rcases le_total (d 1) (d 3) with xz | zx
    · exact ⟨Equiv.ofBijective ![0,3,2,1] (by decide),rfl,yx,xz⟩
    · rcases le_total (d 2) (d 3) with yz | zy
      · exact ⟨Equiv.refl _,rfl,yz,zx⟩
      · exact ⟨Equiv.ofBijective ![0,1,3,2] (by decide),rfl,zy,yx⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- With the FP character in the first row, the two short indicator bounds
are valid in every numbering fixing the unit. -/
theorem exists_perron_frame (sd : SelfDualSimples C) (f : Fin 4 ≃ SimpleClass C)
    (un : f 0 = fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (positive : ∀ i : SimpleClass C,
      ‖σ (pivotalDimension ℂ p i.rep)‖ = fusionFPDim ℂ i.rep) :
    let d := (categoryTable ℂ f).fpDim
    let P := Parameters.read (ordinaryTensor f)
    ∃ R : P.RealCharacterFrame d, (∀ i, 1 ≤ d i) ∧
      9*R.degree 0*(∑ a,((R.degree a)⁻¹)^2) ≤ 3*R.degree 0+4+2*(∑ i,d i) ∧
      36*R.degree 0*(∑ a,((R.degree a)⁻¹)^2) ≤
        10*R.degree 0+16+8*(∑ i,d i)+2*(∑ i,d i*(P.tensor i i i : ℝ)) := by
  let P := Parameters.read (ordinaryTensor f)
  have tab : P.tensor=ordinaryTensor f := read_ordinaryTensor sd f un
  have assoc : Associative P.tensor := tab ▸ ordinaryTensor_associative f
  let d := (categoryTable ℂ f).fpDim
  have hd := (categoryTable_laws ℂ f).fpDim_dimensionCharacter
  have fp (i) : d i=fusionFPDim ℂ (f i).rep := categoryTable_fpDim ℂ f i
  have mult (i j) : d i*d j=∑ k,(P.tensor i j k:ℝ)*d k := by
    simpa [tab,ordinaryTensor] using hd.map_mul i j
  have ch : P.IsCharacter d := by
    refine ⟨?_,mult⟩
    have eq := mult 0 0
    simp [P,Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at eq
    exact mul_left_cancel₀ (hd.positive 0).ne' (eq.trans (mul_one _).symm)
  obtain ⟨R⟩ := P.exists_realCharacterFrame assoc d ch
  obtain ⟨m₂,m₃⟩ := spherical_frame_short_moments_of_norm sd f un p hs σ R
    (fun i => (positive _).trans (fp i).symm)
  let b := fusionBasedRingData (C:=C) ℂ
  have hb := (fusionBasedRingData_isFusion (C:=C) ℂ).2
  have one (i) : 1≤d i := by
    rw [fp,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
    exact (b.toPositiveBasis.fpDim_basis_integral_conjugates hb (b.isTransitive_of_unital hb) (f i)).2.1
  exact ⟨R,one,m₂,by rw [read_ordinaryTensor sd f un]; exact m₃⟩

/-- DPP's bound for all self-dual rank-four fusion categories admitting a
spherical structure whose dimensions become the positive dimensions at some
embedding. In particular the bound holds for a pseudo-unitary category with
its positive spherical structure. -/
theorem globalFPDim_lt_3600_of_galois_norm (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (positive : ∀ i : SimpleClass C,
      ‖σ (pivotalDimension ℂ p i.rep)‖=fusionFPDim ℂ i.rep) :
    fusionGlobalFPDim (C:=C) ℂ<3600 := by
  classical
  obtain ⟨e,unit,_⟩ := category_number_duality ℂ rank
  obtain ⟨π,π0,yz,zx⟩ := order_nonunit_three (fun i => fusionFPDim ℂ (e i).rep)
  let f := π.trans e
  have un : f 0=fusionUnitClass ℂ := by simp [f,π0,unit]
  obtain ⟨R,one,m₂,m₃⟩ := exists_perron_frame sd f un p hs σ positive
  have tab := read_ordinaryTensor sd f un
  have bound := Parameters.degree_lt_3600_of_short_moments R one
    (fun i j k => by rw [tab]; exact Int.natCast_nonneg _) (by simpa only [categoryTable_fpDim,f,Equiv.trans_apply] using yz)
    (by simpa only [categoryTable_fpDim,f,Equiv.trans_apply] using zx) m₂ m₃
  rw [←categoryTable_globalFPDim ℂ f]
  simpa only [Parameters.RealCharacterFrame.degree,R.first,FusionTable.globalFPDim] using bound

/-- It suffices for the spherical global dimension at one embedding to
equal the global Frobenius–Perron dimension. -/
theorem globalFPDim_lt_3600_of_galois_global (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (eq : σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=
      (fusionGlobalFPDim (C:=C) ℂ:ℂ)) : fusionGlobalFPDim (C:=C) ℂ<3600 :=
  globalFPDim_lt_3600_of_galois_norm sd rank p hs σ (norm_galois_pivotalDimension_eq_of_global p hs σ eq)

/-- The integer-dimensional self-dual case of the uniform rank-four bound. -/
theorem globalFPDim_lt_3600_of_weaklyIntegral (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (p : PivotalStructure C) (hs : p.IsSpherical)
    (integer : IsWeaklyIntegralFusion (C:=C) ℂ) : fusionGlobalFPDim (C:=C) ℂ<3600 :=
  globalFPDim_lt_3600_of_galois_norm sd rank p hs (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)
    (norm_pivotalDimension_eq_of_weaklyIntegral p hs integer)

/-- A rational global FP dimension is already an integer, so the same
bound applies to the rational case in DPP's Galois reduction. -/
theorem globalFPDim_lt_3600_of_rational (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (p : PivotalStructure C) (hs : p.IsSpherical)
    (rat : ∃ q : ℚ,fusionGlobalFPDim (C:=C) ℂ=(q:ℝ)) :
    fusionGlobalFPDim (C:=C) ℂ<3600 := by
  apply globalFPDim_lt_3600_of_weaklyIntegral sd rank p hs
  let B := fusionBasedRingData (C:=C) ℂ
  have hb := (fusionBasedRingData_isFusion (C:=C) ℂ).2
  have dims (j : SimpleClass C) : IsIntegral ℤ (fusionFPDim ℂ j.rep) := by
    rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
    exact (B.toPositiveBasis.fpDim_basis_integral_conjugates hb (B.isTransitive_of_unital hb) j).1
  have alg : IsIntegral ℤ (fusionGlobalFPDim (C:=C) ℂ) := by
    rw [fusionGlobalFPDim_eq_sum]
    exact IsIntegral.sum _ fun j _ => (dims j).pow 2
  obtain ⟨q,hq⟩ := rat
  rw [hq] at alg
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp alg)
  exact ⟨z,hq.trans (by exact_mod_cast hz.symm)⟩

end CatLib.RankFour
