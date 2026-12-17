/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.DimensionComparison

public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import CatLib.Classification.RankTwo.Pivotal.PivotalDimension
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.Colimits
public import CatLib.FusionCategory.Center.Limits
public import CatLib.FusionCategory.Center.Linear
public import CatLib.Classification.RankTwo.Center.EndLift
public import CatLib.Classification.RankTwo.Center.CentralClassification

/-! # The rank-two exclusion for the actual Drinfeld center

The induced pivot computes the central dimensions and the twist on the induced
unit. Invertibility of the canonical end comparison gives the induction
formula on simple objects. The remaining twist inputs are finite order and
the vanishing trace on the induced nontrivial simple.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
open scoped QuadraticAlgebra

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Multiplicativity of the pivotal dimension and the rank-two tensor rule give
the quadratic equation for the nonunit dimension. -/
theorem Presentation.pivotalDimension_quadratic (P : Presentation ℂ C)
    (p : PivotalStructure C) (hu : pivotalDimension ℂ p (𝟙_ C) = 1) :
    pivotalDimension ℂ p P.x.rep ^ 2 = 1 + (P.n : ℂ) * pivotalDimension ℂ p P.x.rep := by
  have hc := (P.coordinates (P.x.rep ⊗ P.x.rep)).symm
  rw [GrothendieckRing.of_tensor, ← P.generator, ← map_mul, RingEquiv.symm_apply_apply,
    QuadraticAlgebra.omega_mul_omega_eq_mk] at hc
  have h₁ : Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ P.x.rep ⊗ P.x.rep) = 1 := by
    have h : (Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ P.x.rep ⊗ P.x.rep) : ℤ) = 1 :=
      congrArg QuadraticAlgebra.re hc
    exact_mod_cast h
  have h₂ : Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) = P.n := by
    have h : (Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) : ℤ) = P.n :=
      congrArg QuadraticAlgebra.im hc
    exact_mod_cast h
  rw [pow_two, ← pivotalDimension_tensor, P.pivotalDimension_eq ℂ p hu, h₁, h₂, Nat.cast_one]

variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
  [Fintype (SimpleClass (Center C))]

export CatLib.FusionCenter (centerDimension_eq_pivotalDimension)

/-- For the canonical center twist, the rank-two obstruction requires no
separate dimension character or assumption on the induced unit. -/
theorem Presentation.coefficient_le_one_of_center (P : Presentation ℂ C)
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) {I : C ⥤ Center C}
    (adj : Center.forget C ⊣ I)
    (hcomp : ∀ j : SimpleClass C, IsIso (inductionComparison ℂ adj j.rep))
    (horder : ∀ b : SimpleClass (Center C), IsOfFinOrder (End.of (r.θ.hom.app b.rep)))
    (hzero : r.trace (r.θ.hom.app (I.obj P.x.rep)) = 0) : P.n ≤ 1 := by
  let d := pivotalDimension ℂ p P.x.rep
  have hu : pivotalDimension ℂ p (𝟙_ C) = 1 :=
    (centerDimension_eq_pivotalDimension p r ht (𝟙_ (Center C))).symm.trans (ribbonTrace_tensorUnit ℂ r)
  have hq : d * d = (1 : ℤ) • (1 : ℂ) + (P.n : ℤ) • d := by
    simpa [d, pow_two, zsmul_eq_mul] using P.pivotalDimension_quadratic p hu
  let χ : GrothendieckRing C →+* ℂ :=
    (QuadraticAlgebra.lift ⟨d, hq⟩).toRingHom.comp P.ringEquiv.symm.toRingHom
  letI := FusionCategory.ofExisting ℂ (Center C)
  letI := BraidedFusionCategory.ofExisting ℂ (Center C)
  apply P.coefficient_le_one_of_induction (Center.forget C) adj _ r χ _ horder _ hzero
  · intro j
    let := hcomp j
    exact ⟨P.inductionIsoOfComparison ℂ adj j.rep⟩
  · intro b
    rw [centerDimension_eq_pivotalDimension p r ht, P.pivotalDimension_eq ℂ p hu]
    change _ = (QuadraticAlgebra.lift ⟨d, hq⟩) (P.ringEquiv.symm (GrothendieckRing.of b.rep.1))
    simp [QuadraticAlgebra.lift_apply_apply, P.coordinates, zsmul_eq_mul, d]
  · let e := I.mapIso (fusionUnitClassRepIso (C := C) ℂ)
    have hn := r.θ.hom.naturality e.hom
    change e.hom ≫ r.θ.hom.app (I.obj (𝟙_ C)) = r.θ.hom.app _ ≫ e.hom at hn
    apply (cancel_mono e.hom).mp
    rw [Category.id_comp, ← hn, twist_induced_unit p r.toBraidingTwist ht adj]
    exact Category.comp_id _

end CatLib.RankTwo
