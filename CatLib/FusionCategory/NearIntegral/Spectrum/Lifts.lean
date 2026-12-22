/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:47:00 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Mass
public import CatLib.FusionCategory.Center.TransverseSimples
public import CatLib.FusionCategory.Dimension.GlobalLagrange
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-! # Full faithfulness of the forgetful functor on ordinary central lifts -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ


include h

theorem ordinary_line (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (hs : p.IsSpherical) (b : L) (hz : coeff b ρ = 0) (v : 0 < vacuum b) :
    Line p b (pivotalCharacter p) := by
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨a,d,tr,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  have va : vacuum a.val ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp a.property).2
  obtain ⟨f,m⟩ := h.galois_restriction p hs irr σ ne swap a.val va d
  have fix : σ (pivotalDimension ℂ p b.rep.1) = pivotalDimension ℂ p b.rep.1 := by
    obtain ⟨r,e⟩ := h.object_dimension p b.rep.1
    rw [e,show Module.finrank ℂ (ρ.rep ⟶ b.rep.1) = 0 from hz]
    simp
  obtain ⟨s,ns⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) by rw [vacuum_induction]; exact v)
  have w := transfer_fixed p hs σ.toRingEquiv a.val.rep b.rep tr fix s ns
  have r := congrArg (pivotalCharacter p) f
  rw [pivotalCharacter_of,map_add,map_one,map_zsmul,pivotalCharacter_of,natCast_zsmul,
    nsmul_eq_mul] at r
  rw [r,f,map_add,map_one,map_zsmul,natCast_zsmul,LinearMap.add_apply,Module.End.one_apply,
    ← Nat.cast_smul_eq_nsmul ℂ,LinearMap.smul_apply,add_smul,one_smul,mul_smul] at w
  have t := h.pivotal_eigenline p b s ns (smul_right_injective _
    (show (coeff a.val ρ : ℂ) ≠ 0 by exact_mod_cast m) (add_left_cancel w))
  exact line_of_transfer p b (multiplicity_of_transfer p hs b _ t) _ t

theorem ordinary_hom (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (i j : L)
    (hi : coeff i ρ = 0) (hj : coeff j ρ = 0) :
    Module.finrank ℂ (i.rep.1 ⟶ j.rep.1) = if i = j then 1 else 0 := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  let h' := h
  obtain ⟨S,mem⟩ := h'
  let T := S.tensorPreimage (Center.forget C)
  have test (l : L) : T.mem l ↔ coeff l ρ = 0 := by
    change S.property l.rep.1 ↔ Module.finrank ℂ (ρ.rep ⟶ l.rep.1) = 0
    constructor
    · intro t
      by_contra nz
      exact (mem ρ).mp (t ρ (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz))) rfl
    · intro zero a w
      apply (mem a).mpr
      rintro rfl
      exact (Module.finrank_pos_iff_exists_ne_zero.mpr w).ne' zero
  have tr : Transversal ℂ T.property (centralInductionObj ℂ (𝟙_ C)) := by
    apply (transversal_iff_simple ℂ T).mpr
    intro l hl ne
    have e : Module.finrank ℂ (l.rep.1 ⟶ 𝟙_ C) = vacuum l :=
      (adjointHomLinearEquiv ℂ (inductionAdjunction (C:=C) ℂ).2 l.rep (𝟙_ C)).finrank_eq.symm.trans
        (vacuum_induction l)
    rw [e]
    by_contra nz
    have u0 := (test (u)).mp T.unit
    exact ne ((ordinary_line h irr hs l ((test l).mp hl) (Nat.pos_of_ne_zero nz)).constituent hs
      (ordinary_line h irr hs (u) u0 (by rw [vacuum_unit]; decide)))
  have ff := (fullOn_iff_finrank ℂ).mp ((transversal_iff_fullOn ℂ T.isTensor).mp tr)
  exact (ff _ _ ((T.simple_rep i).mpr ((test i).mpr hi))
    ((T.simple_rep j).mpr ((test j).mpr hj))).symm.trans (simpleClass_hom_finrank ℂ i j)

open Column

/-- Distinct ordinary central simples give distinct ordinary simples.
The resulting subset of the ordinary labels is nonempty. -/
theorem ordinary_support (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) :
    ∃ T : Finset (SimpleClass C), T.Nonempty ∧ T ⊆ univ.erase ρ ∧
      (∑ i : L, weight ρ i) = ∑ j ∈ T, n j ^ 2 ∧
      ∀ j ∈ T, ∃ Z : Center C, Nonempty (j.rep ≅ Z.1) := by
  let : Nonempty (SimpleClass (Center C)) := ⟨u⟩
  let : Nonempty (SimpleClass C) := ⟨ρ⟩
  let P := univ.filter fun i : L => coeff i ρ = 0
  have test (i : L) : i ∈ P ↔ coeff i ρ = 0 := by simp only [P,mem_filter,mem_univ,true_and]
  have one : u ∈ P := by
    apply (test _).mpr
    obtain ⟨S,mem⟩ := h
    let v := fusionUnitClass (C:=C) ℂ
    have e : (u).rep.1 ≅ v.rep :=
      (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫ (fusionUnitClassRepIso ℂ).symm
    have nz : v ≠ ρ := (mem v).mp S.unit
    exact (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans
      ((simpleClass_hom_finrank ℂ ρ v).trans (ite_eq_right nz.symm))
  have ex (i : L) (hi : i ∈ P) : ∃ j : I, Nonempty (j.rep ≅ i.rep.1) := by
    have t := ordinary_hom h irr i i ((test i).mp hi) ((test i).mp hi)
    let := (IsMultifusionCategory.semisimple (k:=ℂ) i.rep.1).simple_of_end_finrank_one ℂ
      (by simpa only [ite_true,eq_self] using t)
    exact ⟨SimpleClass.of i.rep.1,⟨SimpleClass.repOfIso _⟩⟩
  choose! f iso using ex
  have out (i : L) (hi : i ∈ P) : f i ≠ ρ := by
    intro eq
    have e : Module.finrank ℂ (ρ.rep ⟶ i.rep.1) = 0 := (test i).mp hi
    rw [← eq,(Linear.homCongr ℂ (Iso.refl _) (iso i hi).some.symm).finrank_eq,
      simpleClass_hom_finrank] at e
    simp only [ite_true,eq_self,one_ne_zero] at e
  have inj : Set.InjOn f P := by
    intro i hi j hj e
    have q := ordinary_hom h irr i j ((test i).mp hi) ((test j).mp hj)
    rw [← (Linear.homCongr ℂ (iso i hi).some (iso j hj).some).finrank_eq,
      simpleClass_hom_finrank,e] at q
    by_contra ne
    simp only [ite_true,eq_self,ite_eq_right ne,one_ne_zero] at q
  refine ⟨P.image f,⟨_,mem_image_of_mem f one⟩,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨out i hi,mem_univ _⟩
  · rw [sum_image inj,show (∑ i : L, weight ρ i) = ∑ i ∈ P, (A i)^2 from
        (sum_filter (s:=univ) (p:=fun i : L => coeff i ρ = 0) (f:=fun i => (A i)^2)).symm]
    apply sum_congr rfl
    intro i hi
    apply congrArg (fun a : ℤ => a ^ 2)
    dsimp only
    unfold ordinaryMass
    rw [sum_eq_single (f i)]
    · rw [(Linear.homCongr ℂ (Iso.refl _) (iso i hi).some.symm).finrank_eq,
        simpleClass_hom_finrank]
      simp
    · intro j _ ne
      rw [(Linear.homCongr ℂ (Iso.refl _) (iso i hi).some.symm).finrank_eq,
        simpleClass_hom_finrank,ite_eq_right ne]
      simp
    · simp [out i hi]
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨i.rep,iso i hi⟩

end Spectrum
end CatLib.IsNearIntegralAt
