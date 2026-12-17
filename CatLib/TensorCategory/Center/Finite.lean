/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:01:20 +08:00
-/
module

public import CatLib.TensorCategory.Center.Adjunction
public import CatLib.TensorCategory.Center.EndExistence
public import CatLib.FusionCategory.Center.FiniteLength
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # Finiteness of the Drinfeld center (EGNO 7.13.8)

The regular bimodule description identifies the center. To prove its finiteness
directly, apply central induction to an injective cogenerator. Duality converts
the resulting cogenerator into a projective generator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Opposite
set_option backward.isDefEq.respectTransparency false

section Duality
variable (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The ordinary contravariant equivalence underlying right duality. -/
def rightDualEquivalence : C ≌ Cᵒᵖ := by
  let F : C ⥤ Cᵒᵖ := {
    obj X := op (Xᘁ)
    map f := (fᘁ).op
    map_id X := by simp
    map_comp f g := by simp [comp_rightAdjointMate] }
  let h : F.FullyFaithful := {
    preimage := fun {X Y} f => (rightAdjointMateEquiv X Y).symm f.unop
    map_preimage := by
      intro X Y f
      apply Quiver.Hom.unop_inj
      change rightAdjointMate _ = _
      rw [← rightAdjointMateEquiv_apply, Equiv.apply_symm_apply]
    preimage_map := by
      intro X Y f
      change (rightAdjointMateEquiv X Y).symm (fᘁ) = f
      rw [← rightAdjointMateEquiv_apply, Equiv.symm_apply_apply] }
  let := h.full
  let := h.faithful
  let : F.EssSurj := by
    constructor
    intro Y
    let i := rightDualIso (RightRigidCategory.rightDual (ᘁY.unop)).exact
      (LeftRigidCategory.leftDual Y.unop).exact
    exact ⟨ᘁY.unop, ⟨i.symm.op⟩⟩
  let : F.IsEquivalence := { }
  exact F.asEquivalence

variable {C} [Abelian C]

/-- For a rigid locally finite category a single injective cogenerator
suffices to prove finiteness. -/
theorem FiniteAbelianCategory.ofInjectiveCoseparator (k : Type*) [Field k]
    [Linear k C] [LocallyFinite k C] (I : C) [hi : Injective I] (cog : IsCoseparator I) :
    FiniteAbelianCategory k C := by
  let e := (rightDualEquivalence C).symm
  let hp := Injective.injective_iff_projective_op.mp hi
  let sep := (isSeparator_op_iff I).2 cog
  let := e.toAdjunction.map_projective (op I) hp
  exact ofProjectiveSeparator k (e.functor.obj (op I)) (sep.leftAdjoint_obj e.toAdjunction)

end Duality

namespace CentralEnd
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteMultitensorCategory k C]

/-- The induction end, assembled without assuming that the center is finite. -/
def finiteAdjunction : Σ I : C ⥤ Center C, Center.forget C ⊣ I := by
  choose E ev bij using fun V : C => exists_end k V
  exact adjunction E ev bij

/-- Proposition 7.13.8, finiteness over any field, without semisimplicity. -/
theorem finiteAbelian : FiniteAbelianCategory k (Center C) := by
  let := FusionCenter.centerRigid (C := C)
  obtain ⟨I, hi, cog⟩ := FiniteAbelianCategory.exists_injective_coseparator (C := C) k
  let adj := finiteAdjunction k C
  let := adj.2.map_injective I hi
  exact FiniteAbelianCategory.ofInjectiveCoseparator k (adj.1.obj I) (cog.rightAdjoint_obj adj.2)

/-- The center with its original abelian, linear and braided monoidal structure. -/
@[instance_reducible] def finiteMultitensor : FiniteMultitensorCategory k (Center C) := by
  let := FusionCenter.centerRigid (C := C)
  let : IsMultitensorCategory k (Center C) := { }
  let := finiteAbelian k C
  exact { }

/-- If the original unit has scalar endomorphisms, so does the central unit. -/
@[instance_reducible] def finiteTensor (A : Type*) [Category* A] [FiniteTensorCategory k A] :
    FiniteTensorCategory k (Center A) := by
  let := FusionCenter.centerRigid (C := A)
  let : IsMultitensorCategory k (Center A) := { }
  let := finiteAbelian k A
  let : IsTensorCategory k (Center A) := {
    unit_scalars := Center.scalarEnd k _ (IsTensorCategory.unit_scalars (k := k) (C := A)) }
  exact { }

end CentralEnd
end CatLib
