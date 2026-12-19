/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:54:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedFiniteHom
public import CatLib.TensorCategory.Module.BalancedColimits
public import CatLib.CategoryTheory.Abelian.VectorDualEquivalence
public import CatLib.CategoryTheory.Abelian.OppositeAdjoint

/-! # Right adjoints to restriction of finite vector tests -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Opposite
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
set_option maxHeartbeats 650000
universe v
variable {k : Type v} [Field k] {A B M N : Type*} [Category* A]
    [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A M]
    [Abelian B] [Linear k B] [FiniteAbelianCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
set_option backward.isDefEq.respectTransparency false

namespace vectorRestriction

open FiniteVectorDual

variable (T : RightExactBalancedFunctor A B M N k)

omit [FiniteAbelianCategory k B] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
/-- Evaluating dualized representables on a balanced pairing preserves
finite colimits, including when the pairing does not generate N. -/
theorem probe_colimits :
    PreservesFiniteColimits (probes k N ⋙ T.obj.restrict (ModuleCat.{v} k)) := by
  let U := BalancedBifunctor.forget (C := A) (M := B) (N := M) (E := ModuleCat.{v} k)
  let : ReflectsFiniteColimits U := { reflects := fun _ _ _ => by unfold U; infer_instance }
  let R := probes k N ⋙ T.obj.restrict (ModuleCat.{v} k)
  let : PreservesFiniteColimits (R ⋙ U) := by
    apply preservesFiniteColimits_of_evaluation
    intro x
    exact inferInstanceAs (PreservesFiniteColimits
      (probes k N ⋙ (evaluation _ _).obj (T.obj.toFunctor.obj x)))
  exact preservesFiniteColimits_of_reflects_of_preserves R U

/-- Finite balanced kernels admit right extensions along any right
exact balanced pairing between finite linear abelian categories. -/
instance leftAdjoint : (vectorRestriction T).IsLeftAdjoint := by
  let U := (finiteBalancedValues k A B M).ι ⋙ (rightExactBalanced A B M (ModuleCat.{v} k) k).ι
  let R := probes k N ⋙ T.obj.restrict (ModuleCat.{v} k)
  let : PreservesFiniteColimits R := probe_colimits T
  let : (probes k N).Additive := rightExactFunctor_le_additiveFunctor _ _ _
    (inferInstanceAs (PreservesFiniteColimits (probes k N)))
  let : R.Additive := by
    constructor
    intro X Y f g
    apply BalancedBifunctor.Hom.ext
    ext x : 2
    exact NatTrans.congr_app ((probes k N).map_add (f := f) (g := g)) (T.obj.toFunctor.obj x)
  let : R.Linear k := by
    constructor
    intro X Y f r
    apply BalancedBifunctor.Hom.ext
    ext x : 2
    exact NatTrans.congr_app ((probes k N).map_smul r f) (T.obj.toFunctor.obj x)
  apply (Functor.isLeftAdjoint_comp_iff_right (dualYoneda k N) (vectorRestriction T)).mp
  let F := dualYoneda k N ⋙ vectorRestriction T
  let : (F ⋙ U).Additive := inferInstanceAs R.Additive
  let : (F ⋙ U).Linear k := inferInstanceAs (R.Linear k)
  let : PreservesFiniteColimits (F ⋙ U) := inferInstanceAs (PreservesFiniteColimits R)
  apply leftAdjoint_of_opposite k F U
  intro X H
  exact BalancedBifunctor.finite_hom (F.obj X).obj H.obj (F.obj X).property H.property

end vectorRestriction
end CatLib
