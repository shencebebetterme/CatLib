/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:30:51 +08:00
-/
import CatLib.FusionCategory.Morita.RegularCenterPair
import CatLib.TensorCategory.Center.Indecomposable
import CatLib.FusionCategory.SemisimpleRelativeDeligne
import CatLib.TensorCategory.Module.NonzeroRelativeDeligne

open CatLib CategoryTheory MonoidalCategory Limits MonoidalOpposite
open CatLib.FiniteSemisimpleBimoduleCategory
attribute [local instance] FusionCenter.centerRigid
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction linearModule
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable (k : Type*) [Field k] (C : Type*) [Category* C]

example [IsAlgClosed k] [FiniteMultitensorCategory k C]
    (hc : IsIndecomposableMultitensorCategory C) (nz : ∃ X : C, ¬ IsZero X) :
    Nonempty (FiniteTensorCategory k (Center C)) := by
  let := CentralEnd.finiteAbelian k C
  let := CentralEnd.isTensorOfIndecomposable k hc nz
  exact ⟨FiniteTensorCategory.ofExisting k (Center C)⟩

example [MultifusionCategory k C] :
    MonoidallyIsomorphic (regular k C).centerPair
      (((FusionCenter.reverseBraided (A := Center C)).prod (Center.ofBraided (Center C)) ⋙
        tensor (Center (Center C))) ⋙ FusionCenter.mapEquivalence (BimoduleFunctor.regularCenter C)) :=
  regular_centerPair k C

#print axioms CatLib.CentralEnd.isTensorOfIndecomposable
#print axioms CatLib.FiniteSemisimpleBimoduleCategory.regular_centerPair

open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor

universe v
example {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C M N P : Type v} [Category.{v} C] [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [MultifusionCategory k C] [Abelian M] [Abelian N] [Abelian P]
    [Linear k M] [Linear k N] [Linear k P] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory Cᴹᵒᵖ M k] [LinearModuleCategory C N k]
    [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
    [∀ m : M, (MonoidalRightAction.actionLeft C m).Linear k]
    [∀ X : C, (MonoidalRightAction.actionRight M X).Linear k]
    (T : RelativeDeligneTensorProduct.{v,v} (C := C) (M := M) (N := N) (P := P) k)
    (hc : IsIndecomposableMultitensorCategory C)
    (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
    (m : M) (hm : ¬ IsZero m) (n : N) (hn : ¬ IsZero n) :
    (∀ p : P, IsFiniteSemisimple p) ∧ ∃ p : P, ¬ IsZero p :=
  ⟨(T.finiteSemisimple k sM sN).2, T.exists_nonzero hc m hm n hn⟩

#print axioms RelativeDeligneTensorProduct.finiteSemisimple
#print axioms RelativeDeligneTensorProduct.exists_nonzero
