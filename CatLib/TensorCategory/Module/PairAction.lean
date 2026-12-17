/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:34:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairExtension
public import CatLib.TensorCategory.Module.ActionFirstRightExact
public import CatLib.TensorCategory.Module.RightExactEndAction
public import CatLib.TensorCategory.Module.SimultaneousCenter

/-! # The simultaneous action of a monoidal Deligne product

The comparison on pure pairs intertwines composition and the unit. Its
extension is exact in the acting object by rigidity. This realizes the
dual appearing on the left of EGNO (7.49).
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace PairEvaluation
open DeligneTensorProduct Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance 2000] Abelian.toPreadditive
universe v u
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Abelian (DualModuleCategory C M k)] [Linear k (DualModuleCategory C M k)]
    [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k
local notation "P₀" => pure k C M

variable [LinearModuleCategory (DualModuleCategory C M k) M k]
    {E : Type*} [Category* E] [FiniteMultitensorCategory k E]
    (T : DeligneTensorProduct.{v,u} k C (DualModuleCategory C M k) E) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "G" => extension T
local notation "t" => comparison T

/-- The monoidal action induced by the lifted tensor functor. -/
@[instance_reducible] def action : MonoidalLeftAction E M :=
  RightExactLinearFunctor.action k G

/-- Compatibility of the Deligne comparison with the two actions. -/
def simultaneous :
    letI := action T
    SimultaneousAction J :=
  letI := action T
  { iso P m := ((rightExactLinear k M M).ι.mapIso ((t).app P)).app m
    natural {P Q} {m n} f g := by
      rw [actionHom_def, Category.assoc]
      change ((G).map ((J).map f)).hom.app m ≫ ((G).obj ((J).obj Q)).obj.map g ≫
          ((t).hom.app Q).hom.app n =
        ((t).hom.app P).hom.app m ≫ P.2.unmop.obj.toFunctor.map (f.1 ⊙ₗₘ g) ≫
          f.2.unmop.hom.hom.app (Q.1 ⊙ₗ n)
      have h := congrArg (fun s => s.hom.app m) ((t).hom.naturality f)
      change ((G).map ((J).map f)).hom.app m ≫ ((t).hom.app Q).hom.app m =
        ((t).hom.app P).hom.app m ≫ ((P₀).map f).hom.app m at h
      erw [((t).hom.app Q).hom.naturality g, ← Category.assoc, h, Category.assoc]
      congr 1
      change (P.2.unmop.obj.toFunctor.map (f.1 ⊵ₗ m) ≫ f.2.unmop.hom.hom.app _) ≫
        Q.2.unmop.obj.toFunctor.map (Q.1 ⊴ₗ g) = _
      rw [Category.assoc, ← f.2.unmop.hom.hom.naturality,
        ← P.2.unmop.obj.toFunctor.map_comp_assoc, actionHom_def]
    assoc P Q m := by
      have c : δ G ((J).obj P) ((J).obj Q) ≫ ((t).hom.app P ⊗ₘ (t).hom.app Q) =
          (G).map (μ J P Q) ≫ (t).hom.app (P ⊗ Q) ≫ δ P₀ P Q := by
        apply (cancel_epi (μ G ((J).obj P) ((J).obj Q))).mp
        rw [μ_δ_assoc, ← Category.assoc, ← comp_μ, NatTrans.IsMonoidal.tensor_assoc, μ_δ, Category.comp_id]
      have h := congrArg (fun s => s.hom.app m) c
      rw [RightExactLinearFunctor.actionAssoc_hom k G]
      change (δ G _ _).hom.app m ≫ ((G).obj ((J).obj P)).obj.map (((t).hom.app Q).hom.app m) ≫
        ((t).hom.app P).hom.app (((P₀).obj Q).obj.obj m) =
        ((G).map (μ J P Q)).hom.app m ≫ ((t).hom.app (P ⊗ Q)).hom.app m ≫ (δ P₀ P Q).hom.app m
      erw [((t).hom.app P).hom.naturality (((t).hom.app Q).hom.app m)]
      simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        RightExactLinearFunctor.tensorHom_hom, NatTrans.hcomp_app, RightExactLinearFunctor.tensor_obj,
        Functor.comp_obj] using h
    unit m := by
      have c : (G).map (ε J) ≫ (t).hom.app _ = η G ≫ ε P₀ := by
        rw [← NatTrans.IsMonoidal.unit (τ := (t).hom), comp_ε, ← Category.assoc, η_ε_assoc]
      rw [RightExactLinearFunctor.actionUnit_hom k G]
      exact congrArg (fun s => s.hom.app m) c }

/-- The simultaneous action is a linear module category. -/
theorem linearModule :
    letI := action T
    LinearModuleCategory E M k := by
  let := action T
  have : ∀ n : M, PreservesFiniteColimits (actionRight E n) := fun n => (extension_rex T n).1
  exact {
    additive_left X := rightExactFunctor_le_additiveFunctor M M _ ((G).obj X).property.1
    linear_left X := ((G).obj X).property.2
    linear_right m := (extension_rex T m).2
    leftExact_right m := actionRight_preservesFiniteLimits k m
    rightExact_right m := (extension_rex T m).1 }

end PairEvaluation
end CatLib.DualModuleCategory
