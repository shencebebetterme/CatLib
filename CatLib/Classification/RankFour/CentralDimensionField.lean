/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:25:22 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DimensionFieldDegrees
public import CatLib.FusionCategory.Center.GaloisUnitAction
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Sphericalization.SignedAssociativity

/-! # Descent of the signed dimension field

A conjugate of the signed dimension character fixing the ordinary global
dimension acts by signs on the fusion channels of the base. A nonidentity
action gives a faithful grading by the cyclic group of order two.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization
open IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- On either lift of a base simple the Galois ratio is the same. Thus each
nonzero base tensor channel imposes a multiplicative relation. -/
theorem galoisRatio_base_channel (sd : SelfDualSimples C) (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ))
    (i j l : SimpleClass C) (nz : fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0) :
    let q (t : SimpleClass C) := σ (positiveLiftDimension sd t) / positiveLiftDimension sd t
    q l = q i * q j := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let := FusionCategory.center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  have fixCover : σ (fusionGlobalFPDim (C := Cover sd) ℂ : ℂ) =
      (fusionGlobalFPDim (C := Cover sd) ℂ : ℂ) := by
    rw [globalFPDim_twice, Complex.ofReal_mul, map_mul, fixD]
    norm_num [map_ofNat]
  have nz' : ∃ b : Bool, signMultiplicity sd b i j l ≠ 0 := by
    by_contra! h
    apply nz
    rw [← signMultiplicity_add sd i j l, h, h]
  obtain ⟨b, nb⟩ := nz'
  let r (s : Bool) (t : SimpleClass C) := ((simpleClasses sd) (s,t)).rep
  have channel : fusionMultiplicity ℂ (r false i) (r false j) (r b l) ≠ 0 := by
    rw [fusionMultiplicity_congr ℂ (signedObjectIso sd false i) (signedObjectIso sd false j) (signedObjectIso sd b l)]
    exact (signedOutput sd b i j l) ▸ nb
  have h := InducedUnit.galois_ratio_on_channel (coverPivotal sd) (coverPivotal_spherical sd)
    (fun t => cover_selfDual sd t.rep) σ fixCover (r false i) (r false j) (r b l) channel
  cases b <;> simpa [r, dimension_signed_simple] using h

/-- The grading furnished by a conjugate signed dimension moving a simple,
with the global FP dimension fixed (Proposition 6.3). -/
theorem grading_of_moved_signed_dimension (sd : SelfDualSimples C) (σ : ℂ ≃+* ℂ)
    (fixD : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) = (fusionGlobalFPDim (C := C) ℂ : ℂ))
    (moved : ∃ i : SimpleClass C, σ (positiveLiftDimension sd i) ≠ positiveLiftDimension sd i) :
    ∃ γ : FusionGrading ℂ C (Multiplicative (ZMod 2)), γ.IsFaithful := by
  let q (i : SimpleClass C) := σ (positiveLiftDimension sd i) / positiveLiftDimension sd i
  let u := fusionUnitClass (C := C) ℂ
  have qu : q u = 1 := by simp [q,u,positiveLiftDimension_unit]
  have mult := galoisRatio_base_channel sd σ fixD
  have sign (i : SimpleClass C) : q i=1 ∨ q i = -1 := by
    have dual : i = fusionDualClass ℂ i := by
      let := simple_rightDual ℂ i.rep
      exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr (sd i))
    have nz : fusionMultiplicity ℂ i.rep i.rep u.rep ≠ 0 := by
      have h := fusionMultiplicity_unit ℂ i i
      have one : fusionMultiplicity ℂ i.rep i.rep u.rep = 1 := by
        exact_mod_cast (by simpa only [← dual, ite_true] using h :
          (fusionMultiplicity ℂ i.rep i.rep (fusionUnitClass ℂ).rep : ℤ) = 1)
      exact one ▸ Nat.one_ne_zero
    have h : q u = q i * q i := mult i i u nz
    rw [qu] at h
    exact sq_eq_one_iff.mp (by simpa [pow_two] using h.symm)
  let neg : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have negneg : neg * neg = 1 := by decide
  let γ : FusionGrading ℂ C (Multiplicative (ZMod 2)) := {
    degree i := if q i = 1 then 1 else neg
    mul_degree i j l nz := by
      have m : fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0 := by
        intro h
        apply nz
        change (fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) i*(fusionClassBasis ℂ) j) l=0
        rw [fusionClassBasis_mul_coeff]
        exact_mod_cast h
      have h : q l = q i*q j := mult i j l m
      rcases sign i with hi|hi <;> rcases sign j with hj|hj <;>
        simp only [hi,hj] at h ⊢ <;> norm_num [h,negneg] }
  obtain ⟨i, moved⟩ := moved
  have ne : q i ≠ 1 := by
    intro eq
    have nz : positiveLiftDimension sd i ≠ 0 := simple_quantumDimension_ne_zero ℂ (lift sd i.rep).1
    exact moved ((div_eq_one_iff_eq nz).mp eq)
  refine ⟨γ,fun g => ?_⟩
  rcases (show ∀ z : Multiplicative (ZMod 2), z=1 ∨ z=neg by decide) g with rfl|rfl
  · exact ⟨u,by simp [γ,qu]⟩
  · exact ⟨i,by simp [γ,ne]⟩

/-- In a nonspherical self-dual category of rank four, the dimension field
of the spherical cover equals the field generated by the global
Frobenius–Perron dimension. In particular there is no quadratic-over-
quadratic exceptional tower. -/
theorem signedDimensionField_eq_perron_of_strict (sd : SelfDualSimples C)
    (hr : Fintype.card (SimpleClass C)=4) (gap : StrictPerronBounds sd) :
    signedDimensionField sd = ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ := by
  let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
  have inc : K ≤ signedDimensionField sd := adjoin_simple_le_iff.mpr (perron_mem_signedDimensionField sd)
  refine le_antisymm ?_ inc
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  by_contra hn
  let : FiniteDimensional ℚ (signedDimensionField sd) := (signedDimensionField_finite sd).1
  have alg := le_algebraicClosure ℚ ℂ (signedDimensionField sd)
  have hi : positiveLiftDimension sd i ∈ signedDimensionField sd := subset_adjoin ℚ _ ⟨i,rfl⟩
  obtain ⟨σ, fixK, moved⟩ := exists_aut_fixing_field_moving (K := K) (le_trans inc alg) (alg hi) hn
  obtain ⟨γ, faith⟩ := grading_of_moved_signed_dimension sd σ
    (fixK _ (mem_adjoin_simple_self ℚ _)) ⟨i,moved⟩
  let s := FusionCenter.simpleDoubleDualIso (C := C) ℂ
  exact ((strictPerronBounds_iff sd s).mp gap) (conjugate_dimension_of_nontrivial_grading sd hr γ faith s)

/-- Equality of the signed and Perron fields for nonspherical categories. -/
theorem signedDimensionField_eq_perron_of_nonspherical (sd : SelfDualSimples C)
    (hr : Fintype.card (SimpleClass C)=4) (ns : ¬AdmitsSphericalStructure C) :
    signedDimensionField sd = ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ :=
  signedDimensionField_eq_perron_of_strict sd hr (strictPerronBounds_of_nonspherical sd ns)

end CatLib.RankFour
