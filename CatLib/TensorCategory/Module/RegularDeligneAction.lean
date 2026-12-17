/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:19:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.SandwichExtension
public import CatLib.TensorCategory.Module.ActionFirstRightExact
public import CatLib.TensorCategory.Module.DeligneEndMonoidal
public import CatLib.TensorCategory.Module.RightExactEndAction
public import CatLib.TensorCategory.Module.EnvelopingCenter

/-! # The regular action of a monoidal Deligne product

For any finite multitensor category, extend the sandwich action
from pure pairs to the whole enveloping category. Its dual category
identifies monoidally and linearly with the Drinfeld center.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal DeligneTensorProduct
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
set_option quotPrecheck false

universe u v l
variable {k : Type l} [Field k] {C : Type u} [Category.{v} C]
    [FiniteMultitensorCategory k C]
    {E : Type*} [Category* E] [Abelian E] [Linear k E] [MonoidalCategory E]
    [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
    (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "G" => sandwichExtension T
local notation "t" => sandwichComparison T
local notation "F" => pureSandwich k C

instance sandwichExtension_monoidal : (G).Monoidal :=
  EndFamily.monoidalOfExterior T G (sandwichExtension_rex T) F t

instance sandwichComparison_monoidal : (t).hom.IsMonoidal :=
  EndFamily.monoidalOfExterior_isMonoidal T G (sandwichExtension_rex T) F t

/-- The canonical regular action on the third object. -/
@[instance_reducible] def deligneAction : MonoidalLeftAction E C :=
  RightExactLinearFunctor.action k G

/-- The comparison on exterior pairs satisfies the two module coherence diagrams. -/
def deligneRegularEnvelopingAction :
    letI := deligneAction T
    RegularEnvelopingAction J :=
  letI := deligneAction T
  { iso P M := ((rightExactLinear k C C).ι.mapIso ((t).app P)).app M
    natural {P Q} {M N} f g := by
      rw [actionHom_def, Category.assoc]
      change ((G).map ((J).map f)).hom.app M ≫ ((G).obj ((J).obj Q)).obj.map g ≫ ((t).hom.app Q).hom.app N =
        ((t).hom.app P).hom.app M ≫ ((f.1 ⊗ₘ g) ⊗ₘ f.2.unmop)
      have h := congrArg (fun s => s.hom.app M) ((t).hom.naturality f)
      change ((G).map ((J).map f)).hom.app M ≫ ((t).hom.app Q).hom.app M =
        ((t).hom.app P).hom.app M ≫ (f.1 ▷ M ⊗ₘ f.2.unmop) at h
      erw [((t).hom.app Q).hom.naturality g, ← Category.assoc, h, Category.assoc]
      congr 1
      change (f.1 ▷ M ⊗ₘ f.2.unmop) ≫ (Q.1 ◁ g) ▷ Q.2.unmop = _
      rw [← tensorHom_id (Q.1 ◁ g), tensorHom_comp_tensorHom, Category.comp_id, ← MonoidalCategory.tensorHom_def]
    assoc P Q M := by
      have comparison : δ G ((J).obj P) ((J).obj Q) ≫ ((t).hom.app P ⊗ₘ (t).hom.app Q) =
          (G).map (μ J P Q) ≫ (t).hom.app (P ⊗ Q) ≫ δ F P Q := by
        apply (cancel_epi (μ G ((J).obj P) ((J).obj Q))).mp
        rw [μ_δ_assoc, ← Category.assoc, ← comp_μ, NatTrans.IsMonoidal.tensor_assoc, μ_δ, Category.comp_id]
      have h := congrArg (fun s => s.hom.app M) comparison
      rw [RightExactLinearFunctor.actionAssoc_hom k G]
      change (δ G _ _).hom.app M ≫ ((G).obj ((J).obj P)).obj.map (((t).hom.app Q).hom.app M) ≫
        ((t).hom.app P).hom.app (((F).obj Q).obj.obj M) =
        ((G).map (μ J P Q)).hom.app M ≫ ((t).hom.app (P ⊗ Q)).hom.app M ≫ (sandwichAssoc P Q M).hom
      erw [((t).hom.app P).hom.naturality (((t).hom.app Q).hom.app M), ← pureSandwich_δ_app k C]
      simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        RightExactLinearFunctor.tensorHom_hom, NatTrans.hcomp_app, RightExactLinearFunctor.tensor_obj,
        Functor.comp_obj] using h
    unit M := by
      have comparison : (G).map (ε J) ≫ (t).hom.app _ = η G ≫ ε F := by
        rw [← NatTrans.IsMonoidal.unit (τ := (t).hom), comp_ε, ← Category.assoc, η_ε_assoc]
      have h := congrArg (fun s => s.hom.app M) comparison
      rw [RightExactLinearFunctor.actionUnit_hom k G, ← pureSandwich_ε_app k C]
      exact h }

variable [LocallyFinite k E]

/-- The lift is right exact, hence exact by rigidity of the acting category. -/
theorem deligneLinearModule :
    letI := deligneAction T
    LinearModuleCategory E C k :=
  letI := deligneAction T
  letI : IsMultitensorCategory k E := {}
  letI (m : C) : PreservesFiniteColimits (actionRight E m) := (sandwichExtension_rex T m).1
  { additive_left X := rightExactFunctor_le_additiveFunctor C C _ ((G).obj X).property.1
    linear_left X := ((G).obj X).property.2
    linear_right m := (sandwichExtension_rex T m).2
    leftExact_right m := actionRight_preservesFiniteLimits k m
    rightExact_right m := (sandwichExtension_rex T m).1 }

/-- EGNO Proposition 7.13.8 for every monoidal Deligne product of a
finite multitensor category with its tensor reverse. -/
def centerEquivalence :
    letI := deligneAction T
    DualModuleCategory E C k ≌ Center C :=
  letI := deligneAction T
  letI := deligneLinearModule T
  RegularEnvelopingAction.dualCenterEquivalence T (deligneRegularEnvelopingAction T)

instance centerEquivalence_monoidal :
    letI := deligneAction T
    (centerEquivalence T).functor.Monoidal := by
  letI := deligneAction T
  letI := deligneLinearModule T
  exact inferInstanceAs (RegularEnvelopingAction.dualCenterEquivalence T
    (deligneRegularEnvelopingAction T)).functor.Monoidal

theorem centerEquivalence_linear :
    letI := deligneAction T
    letI := deligneLinearModule T
    (centerEquivalence T).functor.Linear k := by
  let := deligneAction T
  let := deligneLinearModule T
  change (RegularEnvelopingAction.dualCenterEquivalence T
    (deligneRegularEnvelopingAction T)).functor.Linear k
  infer_instance

end CatLib.InternalHochschild
