/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:43:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor
public import CatLib.TensorCategory.Module.RightExactEndAction

/-! # The regular left action of the multifusion enveloping category

Exterior pairs act by tensoring on the left and right. The monoidal
comparison on these pairs gives the two coherence identities required
in the internal Hochschild complex of EGNO 7.22.7 and 9.1.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.Monoidal
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [MultifusionCategory k C]
attribute [local instance] MultifusionCategory.reverseTensor DeligneTensorProduct.multifusionProductCategory
local notation "E" => DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ
local notation "J" => (DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ).tensor.obj
local notation "G" => (multifusionSandwichRepresentation k C).functor
local notation "t" => (multifusionSandwichRepresentation k C).compare
local notation "F" => pureSandwich k C

/-- An arbitrary finite sum of exterior pairs acts by the corresponding
sum of sandwich endofunctors. -/
@[instance_reducible] def multifusionAction : MonoidalLeftAction E C :=
  RightExactLinearFunctor.action k G

attribute [local instance] multifusionAction

/-- The action is exact in the enveloping variable and linear in both variables. -/
theorem multifusionLinearModule : LinearModuleCategory E C k := by
  let (X : E) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  exact RightExactLinearFunctor.linearModule_of_projective k G

/-- The two module coherence comparisons follow from the monoidal comparison
between the matrix extension and the sandwich functor on pairs. -/
def multifusionRegularEnvelopingAction : RegularEnvelopingAction J where
  iso P M := ((rightExactLinear k C C).ι.mapIso ((t).app P)).app M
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
    exact h

end CatLib.InternalHochschild
