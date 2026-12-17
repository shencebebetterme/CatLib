/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:12:18 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.CrossingDetection

/-! # Equivalence of braided crossed categories

An equivariant linear tensor equivalence must preserve the degree of all
homogeneous objects, and the tensorator and equivariance data must commute
with the crossings. Gauging detects these last two requirements.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding

open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} (A : CrossedBraiding τ)

/-- Braided crossed equivalence over a fixed group. The monoidal structure
on the underlying functor also governs the equivariance isomorphisms. -/
structure CrossedEquivalence where
  /-- The equivalence with its coherent maps for the group actions. -/
  equiv : ModuleEquivalence (Discrete G) C D
  /-- Linearity over the ground field. -/
  [linear : equiv.toFunctor.Linear k]
  /-- Tensor structure on the underlying functor. -/
  [monoidal : equiv.toFunctor.Monoidal]
  /-- Each of the equivariance isomorphisms is monoidal. -/
  lineator (g : G) : (lineatorIso equiv.toFunctor g).hom.IsMonoidal
  /-- The equivalence is graded. -/
  component {X : C} {g : G} : γ.component k C g X → τ.component k D g (equiv.toFunctor.obj X)
  /-- The equivalence intertwines the crossed braidings. -/
  cross {X : C} {g : G} (hx : γ.component k C g X) (Y : C) :
    μ equiv.toFunctor X Y ≫ equiv.toFunctor.map (B.cross hx Y).hom =
      (A.cross (component hx) (equiv.toFunctor.obj Y)).hom ≫
        (lineatorIso equiv.toFunctor g).hom.app Y ▷ equiv.toFunctor.obj X ≫
          μ equiv.toFunctor ((act C g).obj Y) X

variable {B A}
/-- To check the grading and crossed braiding conditions it suffices to
check ordinary braidedness on the equivariantization. -/
def CrossedEquivalence.ofPreservesGauging (J : ModuleEquivalence (Discrete G) C D)
    [J.toFunctor.Linear k] [J.toFunctor.Monoidal]
    (line : ∀ g : G, (lineatorIso J.toFunctor g).hom.IsMonoidal)
    (p : B.PreservesGauging A J.toModuleFunctor) : CrossedEquivalence B A where
  equiv := J
  lineator := line
  component hx := p.component hx
  cross hx Y := p.cross hx (p.component hx) Y

end CatLib.CrossedBraiding
