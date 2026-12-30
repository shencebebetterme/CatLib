/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:35:54 +08:00
-/
module

public import CatLib.FusionCategory.CentralImage.Equivalence
public import CatLib.FusionCategory.Grading.NeutralDescentFusion
public import CatLib.FusionCategory.Unitarity.Morita

/-! # Unitarizability descends to dominant central images

The right adjoint at the unit recovers a connected étale algebra. The
central image theorem uses the negative tensor product on its modules,
so condensation takes place with the inverse braiding. The functor and
the given braiding need no prior compatibility with a dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory GradedHilbert TensorCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
universe v

variable {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory ℂ C] [BraidedCategory C] [FusionCategory ℂ D]

/-- The crossing identity at the tensor unit suffices for descent. -/
theorem UnitCrossing.unitaryModel {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (p : UnitCrossing F) (dom : IsDominant F) (u : Nonempty (UnitaryModel C)) :
    Nonempty (UnitaryModel D) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨I,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint ℂ F
  let A := inducedUnitAlgebra a
  have h : IsConnectedEtaleAlgebraObject ℂ A.X := p.etale ℂ a
  let := h.1.1
  obtain ⟨E,l,⟨m⟩⟩ := p.equivalence ℂ a dom (Iso.refl A)
  let := RightModules.negativeMonoidal A.X
  have e : IsTensorEquivalent ℂ D (RightModules A.X) :=
    (isTensorEquivalent_iff ℂ _ _).mpr
      ⟨E,m,E.functor.additive_of_preserves_binary_products,l⟩
  exact e.unitaryModel_iff.mpr (RightModules.negativeUnitaryModel h u)

/-- Without dominance, the same result holds for the tensor image. -/
theorem UnitCrossing.unitaryImage {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (p : UnitCrossing F) (u : Nonempty (UnitaryModel C)) :
    letI := (subquotientImage.isTensorSubcategory ℂ F).fusionOfAmbient ℂ
    Nonempty (UnitaryModel (subquotientImage F).FullSubcategory) := by
  let := subquotientImage.isMonoidal ℂ F
  let := (subquotientImage.isTensorSubcategory ℂ F).fusionOfAmbient ℂ
  let G := subquotientImage.corestrict F
  let : G.Linear ℂ := ⟨fun f r => (subquotientImage F).ι.map_injective (F.map_smul r f)⟩
  exact p.corestrict.unitaryModel (subquotientImage.dominant_corestrict F) u

/-- Every dominant braided quotient of a unitarizable fusion category is unitarizable. -/
theorem unitaryModel_of_braided [BraidedCategory D] (F : C ⥤ D) [F.Braided]
    [F.Additive] [F.Linear ℂ] (dom : IsDominant F) (u : Nonempty (UnitaryModel C)) :
    Nonempty (UnitaryModel D) :=
  (UnitCrossing.lift (F ⋙ Center.ofBraided D)).unitaryModel dom u

end CatLib.TensorFunctor
