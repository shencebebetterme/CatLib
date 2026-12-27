/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:12:18 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.CrossingDetection

/-! # Functors and equivalences of braided crossed categories

An equivariant linear tensor functor must preserve the degree of all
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

/-- Braided crossed functor over a fixed group. The monoidal structure
on the underlying functor also governs the equivariance isomorphisms. -/
structure CrossedFunctor extends ModuleFunctor (Discrete G) C D where
  [additive : toFunctor.Additive]
  /-- Linearity over the ground field. -/
  [kLinear : toFunctor.Linear k]
  /-- Tensor structure on the underlying functor. -/
  [monoidal : toFunctor.Monoidal]
  /-- Each of the equivariance isomorphisms is monoidal. -/
  lineator (g : G) : (lineatorIso toFunctor g).hom.IsMonoidal
  /-- The functor is graded. -/
  component {X : C} {g : G} : γ.component k C g X → τ.component k D g (toFunctor.obj X)
  /-- The functor intertwines the crossed braidings. -/
  cross {X : C} {g : G} (hx : γ.component k C g X) (Y : C) :
    μ toFunctor X Y ≫ toFunctor.map (B.cross hx Y).hom =
      (A.cross (component hx) (toFunctor.obj Y)).hom ≫
        (lineatorIso toFunctor g).hom.app Y ▷ toFunctor.obj X ≫
          μ toFunctor ((act C g).obj Y) X

attribute [instance] CrossedFunctor.additive CrossedFunctor.kLinear CrossedFunctor.monoidal

/-- A crossed functor inducing an equivalence on the underlying categories. -/
structure CrossedEquivalence extends CrossedFunctor B A, equiv : ModuleEquivalence (Discrete G) C D

instance (e : CrossedEquivalence B A) : e.toFunctor.IsEquivalence := e.equiv.isEquivalence

variable {B A}
/-- To check the grading and crossed braiding conditions it suffices to
check ordinary braidedness on the equivariantization. -/
def CrossedFunctor.ofPreservesGauging (J : ModuleFunctor (Discrete G) C D)
    [J.toFunctor.Additive] [J.toFunctor.Linear k] [J.toFunctor.Monoidal]
    (line : ∀ g : G, (lineatorIso J.toFunctor g).hom.IsMonoidal)
    (p : B.PreservesGauging A J) : CrossedFunctor B A where
  toModuleFunctor := J
  lineator := line
  component hx := p.component hx
  cross hx Y := p.cross hx (p.component hx) Y

/-- The same detection criterion for equivalences. -/
def CrossedEquivalence.ofPreservesGauging (J : ModuleEquivalence (Discrete G) C D)
    [J.toFunctor.Linear k] [J.toFunctor.Monoidal]
    (line : ∀ g : G, (lineatorIso J.toFunctor g).hom.IsMonoidal)
    (p : B.PreservesGauging A J.toModuleFunctor) : CrossedEquivalence B A := by
  let : J.toFunctor.Additive := Functor.additive_of_preserves_binary_products J.toFunctor
  exact { CrossedFunctor.ofPreservesGauging J.toModuleFunctor line p with
          isEquivalence := J.isEquivalence }

end CatLib.CrossedBraiding
