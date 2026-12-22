/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:59:08 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Recovery

/-! # Tensor and unit tests for the constructed action -/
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

def delta (X Y : D) :
    s.shift (A) (X ⊗ Y) ⟶ s.shift (A) X ⊗ s.shift (A) Y :=
  (s.atCofree _).hom ≫ δ T.toFunctor X Y ≫ ((s.atCofree X).inv ⊗ₘ (s.atCofree Y).inv)

@[reassoc] theorem delta_eval (X Y : D) :
    delta s X Y ≫ ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom) =
      (s.atCofree _).hom ≫ δ T.toFunctor X Y := by
  rw [delta,assoc,assoc,tensorHom_comp_tensorHom,Iso.inv_hom_id,Iso.inv_hom_id,
    id_tensorHom_id,comp_id]

theorem delta_natural {X Y Z W : D} (f : X ⟶ Z) (g : Y ⟶ W) :
    s.shiftMap (A) (f ⊗ₘ g) ≫ delta s Z W =
      delta s X Y ≫ (s.shiftMap (A) f ⊗ₘ s.shiftMap (A) g) := by
  rw [← cancel_mono ((s.atCofree Z).hom ⊗ₘ (s.atCofree W).hom),assoc,delta_eval,
    cofree_natural_assoc,← δ_natural,assoc,tensorHom_comp_tensorHom,
    cofree_natural,cofree_natural,← tensorHom_comp_tensorHom,delta_eval_assoc]

theorem delta_first (h : H) (X Y : D) :
    s.shiftParam (point (k := k) h) (X ⊗ Y) ≫ delta s X Y =
      delta s X Y ≫ s.shiftParam (point (k := k) h) X ▷ s.shift (A) Y := by
  rw [← cancel_mono ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom),assoc,delta_eval,
    point_op_assoc,s.tensor₁,assoc,← tensorHom_id (s.shiftParam _ _),tensorHom_comp_tensorHom,
    point_op,id_comp,← delta_eval_assoc,← tensorHom_id,tensorHom_comp_tensorHom,comp_id]

theorem delta_second (h : H) (X Y : D) :
    s.shiftParam (point (k := k) h) (X ⊗ Y) ≫ delta s X Y =
      delta s X Y ≫ s.shift (A) X ◁ s.shiftParam (point (k := k) h) Y := by
  rw [← cancel_mono ((s.atCofree X).hom ⊗ₘ (s.atCofree Y).hom),assoc,delta_eval,
    point_op_assoc,s.tensor₂,assoc,← id_tensorHom _ (s.shiftParam _ _),tensorHom_comp_tensorHom,
    point_op,id_comp,← delta_eval_assoc,← id_tensorHom,tensorHom_comp_tensorHom,comp_id]

def tests :
    letI := s.onModules
    Tests k H D := by
  let := s.onModules
  exact {
    pair := delta s
    natural := delta_natural s
    first := delta_first s
    second := delta_second s
    single := s.single
    reindex := s.single_parameter
    universal := s.single_universal }

end Recognition
end CatLib.SchemeAction