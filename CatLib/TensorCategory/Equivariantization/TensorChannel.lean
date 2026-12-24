/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:07:56 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.TensorSewing
public import CatLib.TensorCategory.Equivariantization.StabilizerExtension

/-! # Transport of the tensor channels of an equivariant object

Burciu–Natale, Proposition 3.6. Allowing the two labels to move gives both
the permutation of the summands and the operator on each fixed summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory Semisimple EquivariantObject
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Category* C]
  [CategoricalGroupAction G C] [Abelian C] [Linear k C] [∀ g : G, (act C g).Linear k]
  {U V W V' W' : C} (B D : EquivariantObject G C)

/-- Transport a multiplicity vector to a new representative `V'` of the
class of `T g V`. For `V' = V` this is the stabilizer action. -/
def transportMultiplicity (g : G) (v : (act C g).obj V ≅ V') :
    (V ⟶ B.obj) →ₗ[k] (V' ⟶ B.obj) :=
  (Linear.leftComp k B.obj v.inv).comp (homActObjEquiv k V B g).toLinearMap

theorem transportMultiplicity_apply (g : G) (v : (act C g).obj V ≅ V') (f : V ⟶ B.obj) :
    transportMultiplicity k B g v f = v.inv ≫ (act C g).map f ≫ (B.u g).hom :=
  by simp only [transportMultiplicity, LinearMap.comp_apply, Linear.leftComp_apply,
    LinearEquiv.coe_coe, homActObjEquiv_apply]

variable [MonoidalCategory C] [MonoidalGroupAction G C]

/-- Equation (3.5). Translate the arrow, apply the inverse tensorator,
then identify all three objects with the chosen representatives. -/
def transportFusion (g : G) (u : (act C g).obj U ≅ U)
    (v : (act C g).obj V ≅ V') (w : (act C g).obj W ≅ W') :
    (U ⟶ V ⊗ W) →ₗ[k] (U ⟶ V' ⊗ W') :=
  (Linear.leftComp k _ u.inv).comp <|
    (Linear.rightComp k _ (δ (act C g) _ _ ≫ (v.hom ⊗ₘ w.hom))).comp
      (Functor.mapLinearMap k (act C g))

theorem transportFusion_apply (g : G) (u : (act C g).obj U ≅ U)
    (v : (act C g).obj V ≅ V') (w : (act C g).obj W ≅ W') (f : U ⟶ V ⊗ W) :
    transportFusion k g u v w f =
      u.inv ≫ (act C g).map f ≫ δ (act C g) _ _ ≫ (v.hom ⊗ₘ w.hom) := rfl

/-- The diagonal product of the two multiplicity maps and the fusion operator. -/
def transportChannel (a : StabilizerLift G U)
    (v : (act C a.g).obj V ≅ V') (w : (act C a.g).obj W ≅ W') :
    TensorChannel k U B.obj D.obj V W →ₗ[k] TensorChannel k U B.obj D.obj V' W' :=
  TensorProduct.map (TensorProduct.map (transportMultiplicity k B a.g v)
    (transportMultiplicity k D a.g w)) (transportFusion k a.g a.iso v w)

open StabilizerLift
variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Equivariance of the evaluation map. All intermediate identifications
of the two translated labels cancel, including for non-strict actions. -/
theorem transport_tensorEval (a : StabilizerLift G U)
    (v : (act C a.g).obj V ≅ V') (w : (act C a.g).obj W ≅ W')
    (x : TensorChannel k U B.obj D.obj V W) :
    multiplicityRepresentation k U (B ⊗ D) a (tensorEval k U B.obj D.obj V W x) =
      tensorEval k U B.obj D.obj V' W' (transportChannel k B D a v w x) := by
  suffices (multiplicityRepresentation k U (B ⊗ D) a).comp (tensorEval k U B.obj D.obj V W) =
      (tensorEval k U B.obj D.obj V' W').comp (transportChannel k B D a v w) from
    LinearMap.congr_fun this x
  apply TensorProduct.ext_threefold
  intro f t b
  simp only [LinearMap.comp_apply, multiplicityRepresentation_apply]
  change a.iso.inv ≫ (act C a.g).map (b ≫ (f ⊗ₘ t)) ≫ δ (act C a.g) _ _ ≫
    ((B.u a.g).hom ⊗ₘ (D.u a.g).hom) =
    (transportFusion k a.g a.iso v w b) ≫
      (transportMultiplicity k B a.g v f ⊗ₘ transportMultiplicity k D a.g w t)
  rw [transportFusion_apply, transportMultiplicity_apply, transportMultiplicity_apply]
  simp only [Functor.map_comp, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom]

end CatLib.CategoricalGroupAction
