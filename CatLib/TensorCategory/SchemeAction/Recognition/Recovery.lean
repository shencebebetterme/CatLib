/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:58:39 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Necessity
public import CatLib.TensorCategory.SchemeAction.Modules.Compatibility

/-! # The cofree action monad is the original monad -/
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

theorem bind_eval (X : D) (p : Module.Dual k V.V) :
    s.shiftParam (bind p) X ≫ s.evaluate (A) X (c) = s.evaluate V X p := by
  rw [s.shift_param,show (c).comp (bind p).hom.hom = p from LinearMap.ext (value p)]

def recover :
    letI := s.onModules
    (M) ⟶ T := by
  let := s.onModules
  refine {
    app := fun X => s.evaluate (A) X (c)
    naturality := fun _ _ f => s.shift_map f (c)
    app_η := fun X => ?_
    app_μ := fun X => ?_ }
  · change ((s.shiftUnit X).inv ≫ s.shiftParam (bind (unitFunctional k H)) X) ≫ _ = _
    rw [assoc,bind_eval,s.evaluate_unit]
  · change ((s.shiftAssoc (A) (A) X).inv ≫ s.shiftParam (bind (tensorFunctional (c) (c))) X) ≫ _ =
      (s.shiftMap (A) (s.evaluate (A) X (c)) ≫ s.evaluate (A) _ (c)) ≫ _
    rw [assoc,bind_eval,s.evaluate_product,s.shift_map,assoc]

def recovered :
    letI := s.onModules
    (M) ≅ T := by
  let := s.onModules
  have iso (X : D) : IsIso (((monadToFunctor D).map (recover s)).app X) := by
    change IsIso (s.evaluate (A) X (c))
    rw [← s.cofree_eval]
    infer_instance
  let := NatIso.isIso_of_isIso_app ((monadToFunctor D).map (recover s))
  let := isIso_of_reflects_iso (recover s) (monadToFunctor D)
  exact asIso (recover s)

@[reassoc] theorem cofree_natural {X Y : D} (f : X ⟶ Y) :
    s.shiftMap (A) f ≫ (s.atCofree Y).hom = (s.atCofree X).hom ≫ T.map f := by
  rw [s.cofree_eval,s.cofree_eval,s.shift_map]

@[reassoc] theorem point_op (h : H) (X : D) :
    s.shiftParam (point (k := k) h) X ≫ (s.atCofree X).hom =
      (s.atCofree X).hom ≫ s.op X h := by
  let := s.comm
  rw [s.cofree_eval,point,bind_eval]
  exact s.ev_comm (V := covectors (A)) (c) h

end Recognition
end CatLib.SchemeAction