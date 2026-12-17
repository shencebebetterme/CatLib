/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:58:43 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.StabilizerExtension
public import CatLib.CategoryTheory.Linear.SchurIso
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-! # The kernel of the stabilizer extension (EGNO 4.15.8)

The chosen central embedding acts with weight one on the multiplicity
space. Exactness needs only splitness at the specified simple object.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction.StabilizerLift
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k G : Type*) [Field k] [Group G] {C : Type*} [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C]
    (X : C)

/-- The central scalars commute with every lift. This part does not require simplicity. -/
theorem scalar_range_le_center [∀ g : G, (act C g).Linear k] :
    (scalar k G X).range ≤ Subgroup.center (StabilizerLift G X) := by
  rintro _ ⟨r, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun a => (mul_scalar k G X a r).trans (scalar_mul k G X r a).symm

variable [Simple X]

theorem scalar_injective : Function.Injective (scalar k G X) := by
  intro r s eq
  have inv_eq : (scalar k G X r).iso.inv = (scalar k G X s).iso.inv := by
    have same : (scalar k G X r).iso = (scalar k G X s).iso :=
      eq_of_heq (StabilizerLift.mk.inj eq).2
    exact congrArg Iso.inv same
  rw [scalar_iso_inv, scalar_iso_inv] at inv_eq
  have nz : (oneIso G C).inv.app X ≠ 0 := by
    intro h
    have he := (oneIso G C).inv_hom_id_app X
    rw [h, zero_comp] at he
    exact id_nonzero X he.symm
  exact Units.ext (smul_left_injective k nz inv_eq)

/-- A lift of the identity is a unit scalar by Schur's lemma. -/
theorem range_scalar_eq_ker_proj (split : Function.Bijective (algebraMap k (End X))) :
    (scalar k G X).range = (proj G X).ker := by
  ext a
  constructor
  · rintro ⟨r, rfl⟩
    exact MonoidHom.mem_ker.mpr rfl
  · intro ha
    obtain ⟨g, e⟩ := a
    have hg : g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    subst g
    obtain ⟨r, hr⟩ := exists_unit_smul_iso split e.symm ((oneIso G C).app X).symm
    refine ⟨r, ext_inv rfl ?_⟩
    rw [eqToHom_refl, Category.comp_id, scalar_iso_inv]
    exact hr.symm

/-- The exact sequence `1 → kˣ → G̃_X → G_X → 1` for a split simple. -/
def groupExtensionOfSplit (split : Function.Bijective (algebraMap k (End X))) :
    GroupExtension kˣ (StabilizerLift G X) (simpleStabilizer G X) where
  inl := scalar k G X
  rightHom := proj G X
  inl_injective := scalar_injective k G X
  range_inl_eq_ker_rightHom := range_scalar_eq_ker_proj k G X split
  rightHom_surjective := proj_surjective G X

/-- EGNO 4.15.8 over an algebraically closed field. -/
def groupExtension [IsAlgClosed k] [LocallyFinite k C] :
    GroupExtension kˣ (StabilizerLift G X) (simpleStabilizer G X) :=
  groupExtensionOfSplit k G X (split_of_isAlgClosed C k X)

theorem groupExtension_central [∀ g : G, (act C g).Linear k] [IsAlgClosed k] [LocallyFinite k C] :
    (groupExtension k G X).inl.range ≤ Subgroup.center (StabilizerLift G X) :=
  scalar_range_le_center k G X

end CatLib.CategoricalGroupAction.StabilizerLift
