/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:20:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativePivotal
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Grading.RelativeBraiding
public import CatLib.FusionCategory.Grading.RelativeComparison
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.Crossed.Ribbon

/-!
# Computing the crossed twist by restriction

The ambient center uses the reversed braiding for the convention
`X ⊗ Y ⟶ T g Y ⊗ X`. The crossed twist followed by the equivariant
structure agrees with that ordinary twist on each homogeneous summand.

The result addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Classical
attribute [local instance] relativeFusion relativeFintype centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k G C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
local notation "b" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))
local notation "T" g:max => act R g

namespace RelativeTranslation
variable (s : RelativeTranslation γ hf) (p : PivotalStructure C)
local notation "q" => RelativeCenter.pivotal γ.relativeRetracts p

/-- The twist for the center with its reversed braiding. -/
def reverseTwist (p : PivotalStructure C) : 𝟭 (Center C) ≅ 𝟭 (Center C) :=
  letI := reverseBraiding (Center C)
  (pivotalBraidingTwist (centerPivotal p)).θ

omit [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem reverseTwist_map (V : Center C) :
    letI := q
    (J).map ((reverseTwist p).hom.app V) =
      FusionCategory.rightPartialTrace ((J).obj V) ((b ((J).obj V) V).hom) := by
  let := q
  rw [exchange_restrict]
  let := reverseBraiding (Center C)
  let := centerPivotal p
  have e : (reverseTwist p).hom.app V = FusionCategory.rightPartialTrace V (β_ V V).hom :=
    TensorCategory.pivotalTwist_hom_app_eq_rightPartialTrace V
  rw [e]
  exact RelativeCenter.restrict_rightPartialTrace γ.relativeRetracts p (β_ V V).hom

/-- Calculate the twist against an arbitrary arrow to a generator. -/
theorem twist_map {g : G} {X : R} (hx : γ.relativeGrading.component k R g X)
    {V : Center C} (f : X ⟶ (J).obj V) :
    letI := s.tensorAction
    f ≫ (J).map ((reverseTwist p).hom.app V) =
      s.crossing.twist q hx ≫ (T g).map f ≫ (s.u g V).hom := by
  let := s.tensorAction
  let := q
  rw [reverseTwist_map, ← FusionCategory.rightPartialTrace_comp_left,
    RelativeCenter.exchange_natural, ← FusionCategory.rightPartialTrace_cyclic f (b X V).hom,
    ← s.cross_map ((γ.relativeGrading_component _ _).mp hx) f,
    FusionCategory.rightPartialTrace_comp_right]
  rfl

/-- The equivariance of a restriction is compatible with the evaluation. -/
theorem eval_map (g : G) (V : Center C) :
    letI := s.tensorAction
    ((s.u g (Vᘁ : Center C)).hom ⊗ₘ (s.u g V).hom) ≫ (J).map (ε_ V (Vᘁ : Center C)) =
      μ (T g) ((J).obj (Vᘁ : Center C)) ((J).obj V) ≫ (T g).map ((J).map (ε_ V (Vᘁ : Center C))) ≫
        η (T g) := by
  let := s.tensorAction
  rw [← s.tensorator_u, Category.assoc, ← s.map_u]
  rfl

omit [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem reverseTwist_eval (hp : p.IsSpherical) (V : Center C) :
    (J).map ((reverseTwist p).hom.app (Vᘁ : Center C)) ▷ (J).obj V ≫
      (J).map (ε_ V (Vᘁ : Center C)) =
      (J).obj (Vᘁ : Center C) ◁ (J).map ((reverseTwist p).hom.app V) ≫
        (J).map (ε_ V (Vᘁ : Center C)) := by
  let := FusionCategory.center k C
  let := reverseBraiding (Center C)
  have e : ((reverseTwist p).hom.app V)ᘁ = (reverseTwist p).hom.app (Vᘁ : Center C) :=
    (ribbonOfSphericalPivot k (centerPivotal p) (centerPivotal_spherical hp)).ribbon V
  rw [← e]
  exact congrArg (J).map (rightAdjointMate_comp_evaluation ((reverseTwist p).hom.app V))

/-- The crossed twist of a translated dual can be tested against any map
into the dual of a central generator. -/
theorem twist_translate {g : G} {Y : R}
    (hy : γ.relativeGrading.component k R g⁻¹ ((T g).obj Y))
    {V : Center C} (d : Y ⟶ (J).obj V) :
    letI := s.tensorAction
    s.crossing.twist q hy ≫ (cancelIsoOfMul R (inv_mul_cancel g)).hom.app Y ≫ d =
      ((T g).map d ≫ (s.u g V).hom) ≫ (J).map ((reverseTwist p).hom.app V) := by
  let := s.tensorAction
  have e : (cancelIsoOfMul R (inv_mul_cancel g)).hom.app ((J).obj V) =
      (T g⁻¹).map (s.u g V).hom ≫ (s.u g⁻¹ V).hom :=
    (s.comparison.obj V).cancelIsoOfMul_app (inv_mul_cancel g)
  rw [s.twist_map p hy, Functor.map_comp, Category.assoc ((T g⁻¹).map _), ← e]
  exact _ ≫= ((cancelIsoOfMul R (inv_mul_cancel g)).hom.naturality d).symm

/-- Sphericity forces the crossed twist to be self-dual. -/
theorem twistDual (hp : p.IsSpherical) :
    letI := s.tensorAction
    s.crossing.TwistDual q := by
  let := s.tensorAction
  intro g X hx hy
  obtain ⟨V, ⟨r⟩⟩ := γ.relativeRetracts X
  obtain ⟨d, he⟩ := RelativeCenter.restrict_retract_eval r
  let a := (T g).map d ≫ (s.u g (Vᘁ : Center C)).hom
  have h := congrArg (fun f => (a ⊗ₘ r.i) ≫ f) (reverseTwist_eval (γ := γ) p hp V)
  dsimp only [a] at h
  rw [tensorHom_comp_whiskerRight_assoc, ← s.twist_translate p hy d,
    tensorHom_comp_whiskerLeft_assoc, s.twist_map p hx] at h
  rw [← he, whiskerRight_comp_tensorHom_assoc, Category.assoc, h]
  rw [← whiskerLeft_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, s.eval_map,
    μ_natural_assoc, ← Functor.map_comp_assoc]

end RelativeTranslation
end CatLib.FusionGrading
