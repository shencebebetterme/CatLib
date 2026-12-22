/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:02:12 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Diagonal

/-! # Unit and multiplication for the reconstructed tensor comparisons -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction Bimonad
attribute [local instance] algebra
variable {D : Type*} [Category.{u} D] [TensorCategory k D] [FiniteAbelianCategory k D]
  {T : Monad D} [IsBimonad T] (s : Family k H T)
local notation "M" => leftActionMonad D (cofree k H)

theorem unit_cofree (X : D) :
    letI := s.onModules
    (M).η.app X ≫ (s.atCofree X).hom = T.η.app X := by
  let := s.onModules
  rw [s.cofree_eval]
  exact (recover s).app_η X

theorem mul_cofree (X : D) :
    letI := s.onModules
    (M).μ.app X ≫ (s.atCofree X).hom =
      (s.atCofree (s.shift (A) X)).hom ≫ T.map (s.atCofree X).hom ≫ T.μ.app X := by
  let := s.onModules
  rw [← cofree_natural_assoc,s.cofree_eval,← assoc,s.cofree_eval]
  exact (recover s).app_μ X

theorem coherent :
    letI := s.onModules
    (tests s).Coherent := by
  let := s.onModules
  refine {
    diagonal := simultaneous s
    single_unit := s.single_unit
    single_mul := fun _ _ p q => s.single_product p q
    tensor_unit := ?_
    tensor_mul := ?_ }
  · intro X Y
    rw [← cancel_mono ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom),assoc,evaluate_tensor,
      tensorHom_comp_tensorHom,unit_cofree,unit_cofree]
    exact s.pair_unit X Y
  · intro X Y V W p q
    rw [← cancel_mono ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom),assoc,evaluate_tensor,
      assoc,assoc,tensorHom_comp_tensorHom,mul_cofree,mul_cofree,
      ← tensorHom_comp_tensorHom,← tensorHom_comp_tensorHom]
    erw [evaluate_tensor_assoc s (s.shift (A) X) (s.shift (A) Y) p]
    change (s.shiftAssoc V W _).inv ≫ s.pair _ _ _ _ =
      s.shiftMap V ((tests s).evaluate X Y q) ≫ s.pair V _ _ p ≫ _ ≫ _
    rw [s.pair_product,← assoc (s.pair _ _ _ _),← s.pair_map,assoc,← assoc (s.shiftMap V ((tests s).evaluate X Y q))]
    have h := congrArg (s.shiftMap V) (evaluate_tensor s X Y q)
    change V ⊴ₗ (_ ≫ _) = _ at h
    rw [actionHomRight_comp] at h
    exact congrArg (· ≫ _) h.symm

end Recognition
end CatLib.SchemeAction