/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:31:49 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterVacuum
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.FusionCategory.Dimension.SphericalPerron

/-! # The kernel of the adjoint sum and invertible summands of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing ModularDimension
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C := C)
local notation "D" => fusionGlobalFPDim (C := C) ℂ
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (χ : GrothendieckRing C →+* ℂ) (b : SimpleClass (Center C))
    (row : χ.comp forgetRingHom = hopfLinkCharacter r b)
local notation "S" => centerNormalizedS p r
local notation "u" => fusionUnitClass (C := Center C) ℂ
set_option quotPrecheck false
local notation "g" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
set_option backward.isDefEq.respectTransparency false

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem underlying_unit (inv : IsTensorInvertible b.rep) (m : 0 < vacuum b) :
    Nonempty (b.rep.1 ≅ 𝟙_ C) := by
  rw [vacuum_eq] at m
  obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp m
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple b.rep.1 := (inv.map (Center.forget C)).simple
  let := isIso_of_hom_simple nf
  exact ⟨(asIso f).symm⟩

include hs ht

theorem norm_dimension (pu : IsPseudoUnitary C) :
    ‖ribbonSimpleDimension r b‖ = fusionFPDim ℂ b.rep := by
  obtain ⟨w,e⟩ := pu
  rw [intrinsic_eq_spherical w p hs] at e
  have pos (i : I) : 0 < fusionFPCharacter ℂ (of i.rep) := by
    rw [fusionFPCharacter_of]; exact fusionFPDim_rep_pos ℂ _
  rw [simpleDimension_pivotal]
  apply norm_galois_pivotalDimension_eq_of_global _ r.isSpherical (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) _ b
  change (∑ i : L, ribbonSimpleDimension r i ^ 2) = (fusionGlobalFPDim (C := Center C) ℂ : ℂ)
  rw [center_globalFPDim_square (fusionFPCharacter ℂ) pos,
    Complex.ofReal_pow,← e]
  simpa only [ribbonTrace_id_eq_ribbonSimpleDimension] using center_ribbon_globalDimension_square p r ht
    (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)

include row in
theorem invertible_value (inv : IsTensorInvertible b.rep) :
    χ (V) = g := by
  obtain ⟨e⟩ := underlying_unit b inv (by rw [row_multiplicity p hs r ht χ b row]; decide)
  have h := row_codegree p hs r ht χ b row
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht,
    show pivotalDimension ℂ p b.rep.1 = 1 from
      (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
        (pivotalDimension_iso p e)).trans (pivotalDimension_unit p),mul_one] at h
  exact h

/-- Burciu (6.8), using the pullback along the forgetful ring homomorphism
to specify the character on the center. -/
theorem kernel_iff (pu : IsPseudoUnitary C) :
    χ (V) = (fusionFPCharacter ℂ (V) : ℂ) ↔
      ∃ j : L, IsTensorInvertible j.rep ∧
        0 < Module.finrank ℂ (j.rep ⟶ centralInductionObj ℂ (𝟙_ C)) ∧
        χ.comp forgetRingHom = hopfLinkCharacter r j := by
  obtain ⟨w,h⟩ := pu
  rw [intrinsic_eq_spherical w p hs] at h
  rw [fp_average,← h]
  constructor
  · intro eq
    obtain ⟨j,hj⟩ := (centerHopfCharacter_bijective p hs r ht).2 (χ.comp forgetRingHom)
    refine ⟨j,?_,by rw [vacuum_induction,row_multiplicity p hs r ht χ j hj.symm]; decide,hj.symm⟩
    have q := row_codegree p hs r ht χ j hj.symm
    rw [eq] at q
    have one := mul_left_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
      (q.trans (mul_one _).symm)
    apply tensorInvertible_of_fusionFPDim_sq ℂ j
    rw [← norm_dimension p hs r ht j ⟨w,(intrinsic_eq_spherical w p hs).trans h⟩,one,norm_one,one_pow]
  rintro ⟨j,inv,_,hj⟩
  exact invertible_value p hs r ht χ j hj inv

end CatLib.FusionCenter.Restriction
