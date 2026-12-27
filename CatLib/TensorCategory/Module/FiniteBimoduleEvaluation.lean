/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:29:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteBimoduleEnd

/-! # Evaluation on right exact bimodule endofunctors

The relative center creates finite colimits. Together with pointwise
cokernels in the module dual this detects right exactness after evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "B" => M.endCat
local notation "A" => DualModuleCategory C M.carrier k

/-- Forget both lineators, retaining the underlying endofunctor. -/
def underlying : B ⥤ M.carrier ⥤ M.carrier where
  obj F := F.1.unmop.obj.toFunctor
  map a := a.f.unmop.hom.hom

theorem underlying_rightExact (F : B) : rightExactLinear k M.carrier M.carrier (M.underlying.obj F) :=
  F.1.unmop.property

/-- Evaluation on a single object of the bimodule category. -/
def eval (m : M.carrier) : B ⥤ M.carrier :=
  RelativeCenter.forget M.rightActionDual ⋙ actionRight A m

instance (m : M.carrier) : (M.eval m).Additive := by unfold eval; infer_instance
instance (m : M.carrier) : (M.eval m).Linear k := by unfold eval; infer_instance
instance (m : M.carrier) : PreservesFiniteColimits (M.eval m) := by
  let := DualModuleCategory.evaluation_rightExact k (C := C) m
  unfold eval
  infer_instance

theorem eval_rightExact (m : M.carrier) : rightExactLinear k M.endCat M.carrier (M.eval m) :=
  ⟨inferInstanceAs (PreservesFiniteColimits (M.eval m)), inferInstanceAs ((M.eval m).Linear k)⟩

/-- The underlying transformations determine the bimodule maps. -/
theorem eval_ext {X Y : B} {f g : X ⟶ Y}
    (h : ∀ m, (M.eval m).map f = (M.eval m).map g) : f = g := by
  apply RelativeCenter.Hom.ext
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact h m

variable {J : Type*} [Category* J] [Abelian J] (G : J ⥤ M.endCat)

theorem preservesFiniteColimits_of_eval [G.Additive]
    (h : ∀ m, PreservesFiniteColimits (G ⋙ M.eval m)) : PreservesFiniteColimits G := by
  let F := G ⋙ RelativeCenter.forget M.rightActionDual
  have hc : ∀ {X Y : J} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F :=
    fun f => DualModuleCategory.preservesCokernels_of_evaluation F h f
  let : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesCokernels F
  exact preservesFiniteColimits_of_reflects_of_preserves _ (RelativeCenter.forget M.rightActionDual)

theorem rightExactLinear_of_evaluation [Linear k J]
    (h : ∀ m, IsRightExactLinear k (G ⋙ M.eval m)) : IsRightExactLinear k G := by
  let : G.Additive := ⟨fun {X Y f g} => M.eval_ext fun m => by
    rw [Functor.map_add (M.eval m)]
    let := (h m).1
    exact (G ⋙ M.eval m).map_add (f := f) (g := g)⟩
  let : G.Linear k := ⟨fun {X Y} f c => M.eval_ext fun m => by
    rw [Functor.map_smul (M.eval m)]
    let := (h m).2.1
    exact (G ⋙ M.eval m).map_smul c f⟩
  exact ⟨inferInstance, inferInstance, M.preservesFiniteColimits_of_eval G fun m => (h m).2.2⟩

end CatLib.FiniteBimoduleCategory
