/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:19:52 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Pivotal
public import CatLib.TensorCategory.Equivariantization.Coherence
public import CatLib.TensorCategory.PartialTrace
public import CatLib.TensorCategory.TwistKink

/-!
# Ribbon condition for crossed braidings

We use the convention that a homogeneous first factor of degree `g`
acts on the second via `T g`. Closing the right strand yields a twist
`X ⟶ T g X`. Its duality is expressed using the transported evaluation
so it does not depend on choosing a dual comparison for the action.

Adapted from quantum-topology 4934c65, R1449, GRibbon,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace FusionCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]
    {X Y Z W : C}

theorem rightPartialTrace_comp_left (f : X ⟶ Y) (a : Y ⊗ W ⟶ Z ⊗ W) :
    rightPartialTrace W (f ▷ W ≫ a) = f ≫ rightPartialTrace W a :=
  @Pivotal.rightPartialTrace_comp_left C _ _ W _ _ (ChosenPivotal.leftDualPairing W) _ _ _ f a

theorem rightPartialTrace_comp_right (a : X ⊗ W ⟶ Y ⊗ W) (f : Y ⟶ Z) :
    rightPartialTrace W (a ≫ f ▷ W) = rightPartialTrace W a ≫ f :=
  @Pivotal.rightPartialTrace_comp_right C _ _ W _ _ (ChosenPivotal.leftDualPairing W) _ _ _ a f

theorem rightPartialTrace_cyclic (f : X ⟶ Y) (a : Z ⊗ Y ⟶ W ⊗ X) :
    rightPartialTrace X (Z ◁ f ≫ a) = rightPartialTrace Y (a ≫ W ◁ f) :=
  @Pivotal.rightPartialTrace_cyclic C _ _ X _ Y _ _ (ChosenPivotal.leftDualPairing X) _
    (ChosenPivotal.leftDualPairing Y) _ _ f (ChosenPivotal.matesAgree f) a

end FusionCategory

variable {G : Type*} [Group G] {C : Type*} [Category* C] [CategoricalGroupAction G C]

/-- Cancel a pair of mutually inverse translates. -/
def CategoricalGroupAction.cancelIsoOfMul (C : Type*) [Category* C] [CategoricalGroupAction G C]
    {g h : G} (e : h * g = 1) : act C g ⋙ act C h ≅ 𝟭 C :=
  mulIso C h g ≪≫ eqToIso (congrArg (act C) e) ≪≫ oneIso G C

theorem EquivariantObject.cancelIsoOfMul_app (A : EquivariantObject G C) {g h : G}
    (e : h * g = 1) : (cancelIsoOfMul C e).hom.app A.obj =
      (act C h).map (A.u g).hom ≫ (A.u h).hom := by
  rw [A.mul]
  change _ ≫ _ ≫ _ = _
  congr 1
  have a (t : G) (m : t = 1) :
      (eqToIso (congrArg (act C) m)).hom.app A.obj ≫ (oneIso G C).hom.app A.obj = (A.u t).hom := by
    subst t
    simp
  exact a _ e

namespace CrossedBraiding
open FusionCategory
variable {k : Type*} [Field k] [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]
    [TensorGroupAction k G C] {γ : FusionGrading k C G} (b : CrossedBraiding γ)
    (p : PivotalStructure C) {g : G} {X Y : C}

/-- The positive crossed twist, obtained by closing the second strand. -/
def twist (h : γ.component k C g X) : X ⟶ (act C g).obj X :=
  letI := p
  rightPartialTrace X (b.cross h X).hom

theorem twist_naturality (hx : γ.component k C g X) (hy : γ.component k C g Y) (f : X ⟶ Y) :
    f ≫ b.twist p hy = b.twist p hx ≫ (act C g).map f := by
  let := p
  unfold twist
  rw [← rightPartialTrace_comp_left, b.naturality_left hx hy, ← rightPartialTrace_cyclic,
    b.naturality_right hx, rightPartialTrace_comp_right]

/-- Compatibility of the twist with duality. -/
def TwistDual : Prop :=
  ∀ {g : G} {X : C} (hx : γ.component k C g X)
    (hy : γ.component k C g⁻¹ ((act C g).obj (Xᘁ : C))),
    (b.twist p hy ≫ (cancelIsoOfMul C (inv_mul_cancel g)).hom.app (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C) =
      (act C g).obj (Xᘁ : C) ◁ b.twist p hx ≫ μ (act C g) (Xᘁ : C) X ≫
        (act C g).map (ε_ X (Xᘁ : C)) ≫ η (act C g)

/-- For a fusion grading the dual is already in the inverse component. -/
structure IsRibbon : Prop where
  preserves (g : G) : FusionCenter.PivotalPair.Preserves (act C g) p p
  dual : b.TwistDual p

end CrossedBraiding
end CatLib
