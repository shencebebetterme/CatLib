/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:31:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativePivotal
public import CatLib.TensorCategory.Pivotal.FullSubcategory
public import CatLib.TensorCategory.Center.Pivotal

/-!
# Relative pivotal structures without central generators

For a tensor subcategory with inherited duals, testing against the dual
of a homogeneous object is enough to compute both mates. In particular,
this works even when the grading has infinitely many components and
restriction from the ordinary center need not generate the relative center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ExactPairing Pivotal FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] {P : ObjectProperty C} [P.IsMonoidal] (h : IsTensorSubcategory P)

local notation "R" => RelativeCenter P.ι
local notation "N" => P.FullSubcategory

namespace RelativeHalfBraiding

/-- Crossing the dual test object is determined by crossing the original test object. -/
theorem inv_dual {X : C} (b : RelativeHalfBraiding P.ι X) (T : N) :
    letI := h.rigidCategory
    (b.β (Tᘁ : N)).inv = rotate T.obj (T.objᘁ : C) (b.β T).hom := by
  let := h.rigidCategory
  apply (tensorRightHomEquiv _ T.obj (T.objᘁ : C) X).symm.injective
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [rotate_evaluation]
  have e := b.cross_evaluation T (Tᘁ : N)
  have he : (mapExactPairing P.ι T (Tᘁ : N)).evaluation' = ε_ T.obj (T.objᘁ : C) := by
    change 𝟙 _ ≫ (ε_ T (Tᘁ : N)).hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id, h.evaluation]
  dsimp only [ExactPairing.evaluation] at e he
  rw [he] at e
  exact e

theorem dual_crossing {X : C} (b : RelativeHalfBraiding P.ι X) (T : N) :
    letI := h.rigidCategory
    rightMate (X ⊗ T.obj) ((T.objᘁ : C) ⊗ (Xᘁ : C)) (T.obj ⊗ X)
        ((Xᘁ : C) ⊗ (T.objᘁ : C)) (b.β T).hom =
      ((b.rightDual (Xᘁ : C)).β (Tᘁ : N)).hom := by
  let := h.rigidCategory
  change _ = mate (Y := (Xᘁ : C)) (b.β (Tᘁ : N))
  rw [rightMate_tensor_eq_rotate_rotate, ← b.inv_dual h T]
  apply (tensorRightHomEquiv _ X (Xᘁ : C) _).symm.injective
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [rotate_evaluation, mate_evaluation]
  rfl

end RelativeHalfBraiding

namespace IsTensorSubcategory

variable (p : PivotalStructure C)

/-- The pivot commutes with the relative crossing. Both test objects used
to compute the double mate belong to the tensor subcategory. -/
theorem relativePivotal_comm (X : R) (U : N) :
    letI := h.rigidCategory
    p.iso.hom.app X.1 ▷ U.obj ≫ (((doubleDual R).obj X).2.β U).hom =
      (X.2.β U).hom ≫ U.obj ◁ p.iso.hom.app X.1 := by
  let := h.rigidCategory
  let := p
  let b := X.2
  let d := b.rightDual (X.1ᘁ : C)
  let dd := d.rightDual ((X.1ᘁ : C)ᘁ : C)
  have e := ChosenPivotal.comp_tensorHom_pivotalIso (b.β U).hom
  erw [b.dual_crossing h U, d.dual_crossing h (Uᘁ : N)] at e
  have n := dd.naturality ((p.restrict P.ι).iso.hom.app U)
  change _ ◁ ((p.restrict P.ι).iso.hom.app U).hom ≫ _ =
    _ ≫ ((p.restrict P.ι).iso.hom.app U).hom ▷ _ at n
  rw [h.pivotal_component] at n
  change _ ≫ (dd.β U).hom = (b.β U).hom ≫ _
  erw [← cancel_mono (p.iso.hom.app U.obj ▷ ((X.1ᘁ : C)ᘁ : C)), Category.assoc, ← n,
    ← Category.assoc, ← MonoidalCategory.tensorHom_def]
  erw [← e, MonoidalCategory.tensorHom_def', Category.assoc]
  rfl

/-- The pivot on a relative center with the original duality. -/
@[instance_reducible] def relativePivotal :
    letI := h.rigidCategory
    PivotalStructure R :=
  letI := h.rigidCategory
  RelativeCenter.pivotalOfComm p (h.relativePivotal_comm p)

/-- The lifted pivot makes the actual forgetful functor pivotal. -/
theorem relativePivotal_forget :
    letI := h.rigidCategory
    PivotalPair.Preserves (RelativeCenter.forget P.ι) (h.relativePivotal p) p :=
  letI := h.rigidCategory
  RelativeCenter.pivotalOfComm_forget p (h.relativePivotal_comm p)

/-- Sphericity does not require any finiteness or characteristic hypothesis. -/
theorem relativePivotal_spherical (hp : p.IsSpherical) :
    letI := h.rigidCategory
    (h.relativePivotal p).IsSpherical :=
  letI := h.rigidCategory
  RelativeCenter.pivotalOfComm_spherical p (h.relativePivotal_comm p) hp

end IsTensorSubcategory

end CatLib
