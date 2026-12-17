/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:08:26 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Counit
public import CatLib.TensorCategory.Reconstruction.Quasi.TwistFactors

/-! # Weak bialgebra reconstruction (EGNO 7.23.11)

On three fibers the two orders of projecting onto adjacent balanced
tensor products agree. Each order gives the split threefold comparison,
by one of the Frobenius identities. Via the external action of §5.12
these are precisely the two equalities in (7.84).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidalCategory.ExternalProduct

set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

local notation "H" => End F
local notation "D" => comul k F 1

/-- The idempotent Δ(1) acts by taking the split image of the tensorator. -/
theorem comul_one_app (X Y : C) :
    (externalEndAlgHom k F F D).asHom.app (X,Y) = μ F X Y ≫ δ F X Y := by
  change (externalEndAlgEquiv k F F D).asHom.app (X,Y) = _
  rw [comul_external, external_app]
  change μ F X Y ≫ 𝟙 _ ≫ δ F X Y = _
  rw [Category.id_comp]

/-- The analogous action on three factors. -/
theorem iterate_one_app (X Y Z : C) :
    (tripleEndAlgHom k F (TensorProduct.assoc k H H H
        ((comul k F).rTensor H D))).asHom.app (X,Y,Z) =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z ≫
        δ F (X ⊗ Y) Z ≫ δ F X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃
  intro x y z
  refine (tripleEndAlgHom_apply k F _ (X := X) (Y := Y) (Z := Z) x y z).symm.trans ?_
  rw [TensorProduct.map_map_assoc, eval_left_iterate, comul_apply]
  rfl

section
omit [MonoidalCategory C] [F.LaxMonoidal] [F.OplaxMonoidal] [Abelian C] [Linear k C]
  [FiniteAbelianCategory k C] [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [∀ X, FiniteDimensional k (F.obj X)]

private theorem firstTwo_assoc (t : H ⊗[k] H) :
    Algebra.TensorProduct.assoc k k k H H H (t ⊗ₜ[k] 1) = TensorLeg.firstTwo t := by
  induction t using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]

private theorem lastTwo_assoc (t : H ⊗[k] H) :
    Algebra.TensorProduct.assoc k k k H H H
      ((TensorProduct.assoc k H H H).symm (1 ⊗ₜ[k] t)) = TensorLeg.lastTwo t :=
  (TensorProduct.assoc k H H H).apply_symm_apply _

end

variable [IsSeparableFrobenius F]

theorem comul_one_left :
    (comul k F).rTensor H D =
      (D ⊗ₜ[k] 1) * (TensorProduct.assoc k H H H).symm (1 ⊗ₜ[k] D) := by
  apply (Algebra.TensorProduct.assoc k k k H H H).injective
  rw [map_mul, firstTwo_assoc, lastTwo_assoc]
  apply (tripleEndAlgEquiv k F).injective
  refine End.ext (NatTrans.ext (funext fun (X,Y,Z) => ?_))
  change (tripleEndAlgHom k F (TensorProduct.assoc k H H H
      ((comul k F).rTensor H D))).asHom.app (X,Y,Z) =
    (tripleEndAlgHom k F (TensorLeg.firstTwo D * TensorLeg.lastTwo D)).asHom.app (X,Y,Z)
  rw [iterate_one_app, tripleApp_mul, tripleApp_firstTwo, tripleApp_lastTwo,
    comul_one_app, comul_one_app, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [IsSeparableFrobenius.frobenius_inv_assoc, Functor.LaxMonoidal.associativity_inv_assoc]

theorem comul_one_right :
    (comul k F).rTensor H D =
      (TensorProduct.assoc k H H H).symm (1 ⊗ₜ[k] D) * (D ⊗ₜ[k] 1) := by
  apply (Algebra.TensorProduct.assoc k k k H H H).injective
  rw [map_mul, firstTwo_assoc, lastTwo_assoc]
  apply (tripleEndAlgEquiv k F).injective
  refine End.ext (NatTrans.ext (funext fun (X,Y,Z) => ?_))
  change (tripleEndAlgHom k F (TensorProduct.assoc k H H H
      ((comul k F).rTensor H D))).asHom.app (X,Y,Z) =
    (tripleEndAlgHom k F (TensorLeg.lastTwo D * TensorLeg.firstTwo D)).asHom.app (X,Y,Z)
  rw [iterate_one_app, tripleApp_mul, tripleApp_firstTwo, tripleApp_lastTwo,
    comul_one_app, comul_one_app, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [IsSeparableFrobenius.frobenius_assoc, Functor.OplaxMonoidal.associativity]

attribute [local instance] coalgebra

/-- The algebra of endomorphisms of a left exact separable Frobenius functor
with finite fibers is a weak bialgebra. -/
theorem isWeakBialgebra : IsWeakBialgebra k (End F) where
  comul_mul := comul_mul k F
  comul_one_left := comul_one_left k F
  comul_one_right := comul_one_right k F
  counit_mul := counit_mul k F
  counit_mul_flip := counit_mul_flip k F

end CatLib.FiberEnd.Weak
