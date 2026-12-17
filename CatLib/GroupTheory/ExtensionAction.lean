/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:56:03 +08:00
-/
module

public import CatLib.GroupTheory.ExtensionH2

/-! # The action of the quotient in an extension with abelian kernel -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionH2
universe u v
variable {G A : Type u} [Group G] [CommGroup A] {E : Type v} [Group E]
    (S : GroupExtension A E G)

theorem ker_le_conjAct : S.rightHom.ker ≤ S.conjAct.ker := by
  rw [← S.range_inl_eq_ker_rightHom]
  rintro _ ⟨a,rfl⟩
  apply MonoidHom.mem_ker.mpr
  ext b
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← map_inv, ← map_mul, ← map_mul,
    mul_comm a b, mul_inv_cancel_right]
  rfl

/-- Conjugation on the abelian kernel factors through the projection. -/
def quotientAction : G →* MulAut A :=
  S.rightHom.liftOfRightInverseAux S.surjInvRightHom S.surjInvRightHom.rightInverse_rightHom
    S.conjAct (ker_le_conjAct S)

theorem hasQuotientAction : HasAction (quotientAction S) S := by
  apply (hasAction_iff _).mpr
  apply MonoidHom.ext
  intro e
  exact (MonoidHom.liftOfRightInverseAux_comp_apply S.rightHom S.surjInvRightHom
    S.surjInvRightHom.rightInverse_rightHom S.conjAct (ker_le_conjAct S) e).symm

/-- A choice of section gives coordinates on the middle group and an
isomorphism of extensions with the corresponding crossed product. -/
def crossedEquiv (σ : S.Section) :
    (Crossed.extension (factor_cocycle (hasQuotientAction S) σ)).Equiv S :=
  Crossed.equivOfFactor _ (hasQuotientAction S) σ rfl

end CatLib.ExtensionH2
