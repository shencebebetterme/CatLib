/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:39:08 +08:00
-/
module

public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.FusionCategory.Equivalence
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Pointed.RestrictedDual

/-! # Centers of indecomposable multifusion categories

For the multifusion case of Kong–Zheng (quantum-topology R962), pass to
one diagonal block using the braided Morita equivalence of centers. This
keeps the inherited abelian, linear and rigid structures of the center.
-/

public section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits BlockMorita
open scoped CatLib.SerreSubcategory
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The center of a nonzero indecomposable multifusion category in
characteristic zero is a nondegenerate braided fusion category. -/
theorem fusion_center_of_indecomposable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C]
    (hc : IsIndecomposableMultitensorCategory C) (nz : ∃ X : C, ¬ IsZero X) :
    IsFusionCategory k (Center C) ∧ IsMugerNondegenerate (Center C) := by
  obtain ⟨X,hX⟩ := nz
  have unit : ¬ IsZero (𝟙_ C) := fun h =>
    hX (((tensorRight X).map_isZero h).of_iso (λ_ X).symm)
  obtain ⟨U,s,⟨p⟩⟩ := exists_simple_unit_retract k unit
  let := blockFusion k p
  let := fusionCategory_center k (Block p p)
  let E := diagonalCenterEquivalence k p hc
  exact ⟨IsFusionCategory.ofMonoidalEquivalence k E.equiv,
    IsMugerNondegenerate.of_equivalence E.symm.equiv.functor
      (isMugerNondegenerate_center k)⟩

end CatLib.FusionCenter
