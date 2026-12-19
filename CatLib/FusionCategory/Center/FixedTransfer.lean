/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:47:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterDescent
public import CatLib.FusionCategory.Center.DualCodegreeColumns

/-! # Action of a conjugate pivotal constituent on a fixed dimension -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃+* ℂ)
    (Z B : Center C) [Simple Z] [Simple B]
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting

/-- Action of the conjugate pivotal constituent on each multiplicity space. -/
theorem transfer_conjugate
    (tr : HasTransferCharacter p Z (σ.toRingHom.comp (pivotalCharacter p)))
    (s : B ⟶ centralInductionObj ℂ (𝟙_ C)) (ns : s ≠ 0) :
    ∃ y : ℂ, transferRepresentation p B (of Z.1) s = y • s ∧
      y * pivotalDimension ℂ p B.1 = σ (pivotalDimension ℂ p B.1) * pivotalDimension ℂ p Z.1 := by
  let a := (inductionAdjunction (C := C) ℂ).2
  let E := adjointHomLinearEquiv ℂ a B (𝟙_ C)
  have nf : E s ≠ 0 := fun z => ns (E.map_eq_zero_iff.mp z)
  obtain ⟨f,hf,t⟩ := tr
  obtain ⟨y,hy⟩ := endomorphism_simple_eq_smul_id ℂ (monodromyLoop p B Z)
  have w : transfer p Z.1 B (E s) = y • E s := by
    rw [← monodromyLoop_comp_functional p B Z,← hy]
    change (y • 𝟙 B.1) ≫ _ = _
    rw [Linear.smul_comp,Category.id_comp]
  have e := transfer_evaluation_symmetry p B Z nf hf w (t _)
  change _ = σ ((pivotalCharacter p) (of B.1)) * _ at e
  rw [pivotalCharacter_of] at e
  refine ⟨y,?_,e⟩
  rw [transferRepresentation_of]
  apply E.injective
  rw [map_smul,← w]
  change (s.f ≫ (transferEnd ℂ p Z.1).f) ≫ a.counit.app _ =
    transfer p Z.1 B (s.f ≫ a.counit.app _)
  rw [Category.assoc,transferEnd_counit,transfer_precomp]
  rfl

include hs in
/-- On a multiplicity space of a simple B whose dimension is fixed by σ,
the underlying class of the σ-pivotal constituent acts by its dimension. -/
theorem transfer_fixed
    (tr : HasTransferCharacter p Z (σ.toRingHom.comp (pivotalCharacter p)))
    (eq : σ (pivotalDimension ℂ p B.1) = pivotalDimension ℂ p B.1)
    (s : B ⟶ centralInductionObj ℂ (𝟙_ C)) (ns : s ≠ 0) :
    transferRepresentation p B (of Z.1) s = pivotalDimension ℂ p Z.1 • s := by
  obtain ⟨y,w,e⟩ := transfer_conjugate p σ Z B tr s ns
  rw [eq,mul_comm (pivotalDimension ℂ p B.1)] at e
  have nb : pivotalDimension ℂ p B.1 ≠ 0 := by
    let r := ribbonCenterOfSpherical ℂ p hs
    let b := SimpleClass.of B
    have q := ribbonSimpleDimension_ne_zero r b
    rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r
      (centerBraidingTwist_induced p)] at q
    have h : pivotalDimension ℂ p b.rep.1 = pivotalDimension ℂ p B.1 :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
        (pivotalDimension_iso p ((Center.forget C).mapIso (SimpleClass.repOfIso B)))
    exact h ▸ q
  rw [w,mul_right_cancel₀ nb e]

include hs in
open ModularDimension in
theorem multiplicity_of_transfer [Fintype (SimpleClass (Center C))]
    (b : SimpleClass (Center C)) (χ : GrothendieckRing C →+* ℂ)
    (t : HasTransferCharacter p b.rep χ) : vacuum b = 1 := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  apply row_multiplicity p hs r ht χ b
  suffices (χ.comp forgetRingHom).toIntLinearMap = (hopfLinkCharacter r b).toIntLinearMap from
    RingHom.ext fun x => LinearMap.congr_fun this x
  apply (simpleBasis ℂ).ext
  intro j
  rw [simpleBasis_apply]
  change χ (forgetRingHom _) = hopfLinkCharacter r b _
  have nz := ribbonSimpleDimension_ne_zero r b
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p r ht] at nz
  rw [forgetRingHom_of,hopfLinkCharacter_simple,sMatrix_eq_transfer_character p r ht t,
    centerDimension_eq_pivotalDimension p r ht,mul_div_cancel_right₀ _ nz]

end CatLib.InducedUnit
