/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:32:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnitAlgebra
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionRing.RepresentationIntegrality

/-! # The transfer representation on central multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter
open Polynomial
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Tensoring a loop acts on every multiplicity space of the induced unit,
giving a representation of the ordinary integral Grothendieck ring. -/
def transferRepresentation (p : PivotalStructure C) (Z : Center C) :
    GrothendieckRing C →+* Module.End ℂ (Z ⟶ centralInductionObj ℂ (𝟙_ C)) := by
  classical
  let act (X : C) := Linear.rightComp ℂ Z (transferEnd ℂ p X)
  have congruent {X Y : C} (e : X ≅ Y) : transferEnd ℂ p X = transferEnd ℂ p Y := by
    rw [transferEnd_sum_simples, transferEnd_sum_simples ℂ p Y]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • transferEnd ℂ p i.rep)
      (Linear.homCongr ℂ (Iso.refl i.rep) e).finrank_eq
  refine GrothendieckRing.lift act (fun e => congrArg (Linear.rightComp ℂ Z) (congruent e))
    (fun S hs => ?_) (fun X Y => ?_) ?_
  · apply LinearMap.ext
    intro s
    change s ≫ transferEnd ℂ p S.X₂ = s ≫ transferEnd ℂ p S.X₁ + s ≫ transferEnd ℂ p S.X₃
    rw [transferEnd_sum_simples ℂ p S.X₂, transferEnd_sum_simples ℂ p S.X₁, transferEnd_sum_simples ℂ p S.X₃]
    simp only [fusion_hom_finrank_shortExact ℂ _ S hs,
      add_nsmul, Finset.sum_add_distrib, Preadditive.comp_add]
  · apply LinearMap.ext
    intro s
    change s ≫ transferEnd ℂ p (X ⊗ Y) = (s ≫ transferEnd ℂ p Y) ≫ transferEnd ℂ p X
    rw [transferEnd_tensor, Category.assoc]
  · apply LinearMap.ext
    intro s
    change s ≫ transferEnd ℂ p (𝟙_ C) = s
    rw [← congruent (fusionUnitClassRepIso ℂ), transferEnd_unit_rep, Category.comp_id]

@[simp] theorem transferRepresentation_of (p : PivotalStructure C) (Z : Center C) (X : C)
    (s : Z ⟶ centralInductionObj ℂ (𝟙_ C)) :
    transferRepresentation p Z (GrothendieckRing.of X) s = s ≫ transferEnd ℂ p X := by
  unfold transferRepresentation
  rw [GrothendieckRing.lift_of]
  rfl

/-- Every transfer eigenvalue on an arbitrary multiplicity space is an
algebraic integer, since the Grothendieck ring is finite over the integers. -/
theorem transfer_eigenvalue_isIntegral (p : PivotalStructure C) (Z : Center C) (X : C)
    {f : Z.1 ⟶ 𝟙_ C} (nf : f ≠ 0) {r : ℂ} (hf : transfer p X Z f = r • f) :
    IsIntegral ℤ r := by
  let := FusionCategory.ofExisting ℂ C
  classical
  let a := (inductionAdjunction (C := C) ℂ).2
  let E := adjointHomLinearEquiv ℂ a Z (𝟙_ C)
  let s := E.symm f
  have ns : s ≠ 0 := fun h => nf (by simpa [s] using congrArg E h)
  let T := transferRepresentation p Z (GrothendieckRing.of X)
  have eig : T s = r • s := by
    apply E.injective
    rw [map_smul]
    dsimp only [T]
    rw [transferRepresentation_of]
    change (s.f ≫ (transferEnd ℂ p X).f) ≫ a.counit.app _ = r • E s
    rw [Category.assoc]
    have tr : (transferEnd ℂ p X).f ≫ a.counit.app _ = transfer p X _ (a.counit.app _) :=
      transferEnd_counit ℂ p X
    rw [tr, ← transfer_precomp]
    change transfer p X Z (E s) = r • E s
    simpa only [s, LinearEquiv.apply_symm_apply] using hf
  let : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis (simpleBasis (C := C) ℂ)
  have ti : IsIntegral ℤ T :=
    (IsIntegral.of_finite ℤ (GrothendieckRing.of X)).map (transferRepresentation p Z).toIntAlgHom
  exact integral_of_eigenvalue_of_integral_endomorphism ti
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr eig,ns⟩)

end CatLib.InducedUnit
