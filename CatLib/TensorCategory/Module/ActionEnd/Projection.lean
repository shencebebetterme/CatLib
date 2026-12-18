/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:00:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Dominance
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.TensorCategory.ExactSequence.Central.Projection
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Projection formulas and projective objects for the action adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

open MonoidalOpposite

section
attribute [local instance] compositionMonoidalCategory RightExactLinearFunctor.isMonoidal

@[instance_reducible] def outerMonoidal : (curriedAction C M).Monoidal := by
  letI := endofunctorMonoidalCategory M
  exact inferInstanceAs ((curriedActionMop C M) ⋙
    (Monoidal.equivalenceTransported (unmopEquiv (M ⥤ M))).functor).Monoidal

instance action_monoidal : (action k C M).Monoidal := by
  letI := outerMonoidal k C M
  exact monoidalLift (rightExactLinear k M M) (curriedAction C M)
    (fun X => ⟨(actionLeft_exact X).2, LinearModuleCategory.linear_left X⟩)
end

universe v
section
variable {B N : Type*} [Category.{v} B] [Category.{v} N]
    [FiniteTensorCategory k B] [Abelian N] [Linear k N] [MonoidalLeftAction B N]
    [LinearModuleCategory B N k] [FiniteAbelianCategory k N] [IsAlgClosed k]
    {R : RightExactLinearFunctor k N N ⥤ B} (a : action k B N ⊣ R) (t : TransitiveAction B N)

include a t in
theorem projective_right (F : RightExactLinearFunctor k N N) [Projective F] :
    Projective (R.obj F) := by
  obtain ⟨P⟩ := EnoughProjectives.presentation (R.obj F)
  let := counit_epi k a t F
  let := a.isLeftAdjoint
  let q := (action k B N).map P.f ≫ a.counit.app F
  let := projective_tensor_right P.p (R.obj (𝟙_ _))
  let := Projective.of_iso (TensorFunctor.project a P.p) inferInstance
  let i := Projective.factorThru (𝟙 F) q
  have s : i ≫ q = 𝟙 _ := Projective.factorThru_comp _ _
  exact (show Retract (R.obj F) (R.obj ((action k B N).obj P.p)) from
    ⟨R.map i,R.map q, by rw [← R.map_comp,s,R.map_id]⟩).projective
end

end CatLib.ActionEnd
