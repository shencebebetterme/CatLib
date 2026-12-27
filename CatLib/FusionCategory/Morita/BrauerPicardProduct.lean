/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:59:00 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardGroupoid
public import CatLib.FusionCategory.Morita.FullTranslation
public import CatLib.FusionCategory.Morita.ProductClasses
public import CatLib.TensorCategory.Center.InverseCriterion

/-!
# Relative product in the Brauer–Picard groupoid

An exact Morita module over a fusion category is finite semisimple.
Conversely, an invertible bimodule recovers an exact Morita module via
its right translations. The comparison uses the given actions on both
sides, so it applies to products with prescribed representatives.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FiniteSemisimpleBimoduleCategory
attribute [local instance] FusionCategory.reverseTensor monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

namespace MoritaModule
variable {k : Type u} [Field k] {C D : Type z} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D] (M : MoritaModule k C D)

/-- Exactness implies semisimplicity by acting with the projective unit. -/
theorem semisimple (m : M.carrier) : IsFiniteSemisimple m := by
  have : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) m)
  intro S hS _
  have := (isExactModuleAction_iff_of_projective_unit C).mp M.exactAction S.X₃
  exact ⟨hS.splittingOfProjective⟩

variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D] (M : MoritaModule k C D)

/-- The two linear actions attached to an exact Morita representative. -/
def fusionBimodule : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D where
  carrier := M.carrier
  semisimple := M.semisimple
  leftAt m := ⟨M.linearAction.rightExact_right m,M.linearAction.linear_right m⟩
  leftBy X := ⟨(actionLeft_exact X).2,inferInstance⟩
  rightAt m := by
    let := (rightLinear.{u+1,u} M)
    exact rightExactLinear_comp k M.carrier (F := (unmopEquiv D).inverse)
      ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstanceAs ((mopFunctor D).Linear k)⟩
      (G := actionRight Dᴹᵒᵖ m) ⟨(rightLinear.{u+1,u} M).rightExact_right m,(rightLinear.{u+1,u} M).linear_right m⟩
  rightBy Y := (M.dual.equiv.functor.obj (mop Y)).unmop.property

variable [IsAlgClosed k]

theorem hasInverse : M.fusionBimodule.HasInverse := by
  obtain ⟨N,h⟩ := exists_inverse.{u+1,u} M
  exact ⟨N.fusionBimodule,h⟩

def invertibleRepresentative : InvertibleBimoduleRepresentative.{u+1,u} k C D :=
  ⟨M.fusionBimodule,M.hasInverse⟩

end MoritaModule

namespace BrauerPicard
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    (M N P : BrauerPicard k C)

attribute [local instance] linearModule linearRight

def regular (k : Type u) [Field k] (C : Type (u+1)) [Category.{u} C] [FusionCategory k C] :
    BrauerPicard k C := ⟨FiniteSemisimpleBimoduleCategory.regular k C,regular_hasInverse⟩

omit [CharZero k] in
theorem dualEquivalence : (M.val.bimodule.dualTranslations k).IsEquivalence := by
  obtain ⟨V,⟨p⟩⟩ := M.property
  exact InverseBimoduleCategories.dual_equivalence.{u+1,u} p

/-- Exact Morita presentation using precisely the given right translations. -/
def asMorita : MoritaModule k C C := BimoduleCategory.toMorita.{u+1,u} k M.val.bimodule (dualEquivalence M)

omit [CharZero k] in
theorem recovered : Nonempty (BimoduleCategoryEquivalence C C
    (asMorita M).carrier M.val.carrier) := by
  exact (BimoduleCategory.recover_iff.{u+1,u} k M.val.bimodule (dualEquivalence M) (fun [_] [_] =>
    Nonempty (BimoduleCategoryEquivalence C C (asMorita M).carrier M.val.carrier))).mp
      ⟨BimoduleCategoryEquivalence.refl ..⟩

omit [CharZero k] in
theorem exists_product : ∃ P : BrauerPicard k C, Nonempty (BimoduleTensorProduct.{u,u+1}
    k C C C M.val.carrier N.val.carrier P.val.carrier) := by
  obtain ⟨P,h⟩ := BimoduleCategory.exists_product.{u+1,u} k (dualEquivalence M) (dualEquivalence N)
  exact ⟨P.invertibleRepresentative,h⟩

def product : BrauerPicard k C := (exists_product M N).choose

def relativeProduct : BimoduleTensorProduct.{u,u+1} k C C C
    M.val.carrier N.val.carrier (product M N).val.carrier :=
  (exists_product M N).choose_spec.some

end BrauerPicard
end CatLib
