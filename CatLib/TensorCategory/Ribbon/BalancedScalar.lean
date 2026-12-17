/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:29:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.Trace

/-! # Simple twist scalars without the ribbon condition

A balancing acts on a simple object by a nonzero scalar. Its value on the
dual object need not coincide with this scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C]

/-- The Schur scalar of a balancing, characterized by `θᵢ • 𝟙 i.rep = t.θ.hom.app i.rep`. -/
def balancedTwistScalar (t : BraidingTwist C) (i : SimpleClass C) : k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (split_of_isAlgClosed C k i.rep)).symm
    (End.of (t.θ.hom.app i.rep))

@[simp] theorem balancedTwistScalar_ribbon (r : RibbonStructure C) (i : SimpleClass C) :
    balancedTwistScalar k r.toBraidingTwist i = twistScalar k r i := rfl

variable (t : BraidingTwist C) (i : SimpleClass C)

theorem balancedTwistScalar_smul_id :
    balancedTwistScalar k t i • 𝟙 i.rep = t.θ.hom.app i.rep := by
  let E := AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (split_of_isAlgClosed C k i.rep)
  have h := E.apply_symm_apply (End.of (t.θ.hom.app i.rep))
  change (algebraMap k (End i.rep)) (balancedTwistScalar k t i) = _ at h
  simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom h

theorem balancedTwistScalar_ne_zero : balancedTwistScalar k t i ≠ 0 := by
  intro hz
  have h : t.θ.hom.app i.rep = 0 := by rw [← balancedTwistScalar_smul_id k t i, hz, zero_smul]
  exact Simple.not_isZero i.rep (IsZero.of_mono_eq_zero _ h)

theorem balancedTwistScalar_inv_smul_id :
    (balancedTwistScalar k t i)⁻¹ • 𝟙 i.rep = t.θ.inv.app i.rep := by
  apply (cancel_mono (t.θ.hom.app i.rep)).mp
  rw [Iso.inv_hom_id_app, Linear.smul_comp, Category.id_comp,
    ← balancedTwistScalar_smul_id k t i, inv_smul_smul₀ (balancedTwistScalar_ne_zero k t i)]
  rfl

end CatLib.FusionCenter
