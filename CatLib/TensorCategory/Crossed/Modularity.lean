/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:24:18 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.ModularGauging
public import CatLib.TensorCategory.Crossed.Ribbon
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.TensorCategory.Pivotal.FullSubcategory
public import CatLib.Modular.NondegenerateSMatrix

/-!
# Modularity of a spherical crossed category

Use the ribbon of the restricted pivot on the neutral component. In
all characteristics its modularity is equivalent to Müger nondegeneracy,
and in characteristic zero implies modularity after gauging.

The result addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorSubcategory
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- A right partial trace on a tensor subcategory computes in the
ambient category with its original pivot. -/
theorem rightPartialTrace_restrict {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [MonoidalPreadditive C] {P : ObjectProperty C} [P.IsMonoidal]
    (t : IsTensorSubcategory P) (p : PivotalStructure C) (X : P.FullSubcategory)
    (f : X ⊗ X ⟶ X ⊗ X) :
    letI := t.rigidCategory
    letI := p
    letI := p.restrict P.ι
    (FusionCategory.rightPartialTrace X f).hom =
      FusionCategory.rightPartialTrace X.obj f.hom := by
  let := t.rigidCategory
  let := p
  let := p.restrict P.ι
  have e := t.pivotal_component p X
  have u := t.coevaluation X
  have v := t.evaluation (Xᘁ : P.FullSubcategory)
  change (ρ_ X.obj).inv ≫ X.obj ◁ (η_ X (Xᘁ : P.FullSubcategory)).hom ≫
    (α_ X.obj X.obj (X.objᘁ : C)).inv ≫ f.hom ▷ (X.objᘁ : C) ≫
    (α_ X.obj X.obj (X.objᘁ : C)).hom ≫
    X.obj ◁ (((p.restrict P.ι).iso.hom.app X).hom ▷ (X.objᘁ : C) ≫
      (ε_ (Xᘁ : P.FullSubcategory) ((Xᘁ : P.FullSubcategory)ᘁ : P.FullSubcategory)).hom) ≫
    (ρ_ X.obj).hom = _
  erw [u, e, v]
  rfl

end CatLib.IsTensorSubcategory

namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] {γ : FusionGrading k C G}
    (b : CrossedBraiding γ) (p : PivotalStructure C)

/-- The neutral ribbon uses the same pivot and the braiding induced by crossing. -/
def neutralRibbon (hp : p.IsSpherical) :
    letI := b.neutralBraided
    RibbonStructure (γ.Component 1) := by
  letI := b.neutralBraided
  exact ribbonOfSphericalPivot k _ (hp.restrict (γ.component k C 1).ι)

/-- Closing the crossed twist by the action unit gives precisely the twist
of the neutral ribbon, including the comparison for its inherited duals. -/
theorem neutralRibbon_twist (hp : p.IsSpherical) (X : γ.Component 1) :
    letI := b.neutralBraided
    ((b.neutralRibbon p hp).θ.hom.app X).hom =
      b.twist p X.property ≫ (CategoricalGroupAction.oneIso G C).hom.app X.obj := by
  let := b.neutralBraided
  let := p
  let := p.restrict (γ.component k C 1).ι
  have h : (b.neutralRibbon p hp).θ.hom.app X =
      FusionCategory.rightPartialTrace X (β_ X X).hom :=
    TensorCategory.pivotalTwist_hom_app_eq_rightPartialTrace X
  rw [h]
  have t := γ.neutralClasses.isTensor
  have w : ((β_ X X).hom).hom = (b.cross X.property X.obj).hom ≫
      (CategoricalGroupAction.oneIso G C).hom.app X.obj ▷ X.obj :=
    b.withIso_hom X.property ((CategoricalGroupAction.oneIso G C).app X.obj)
  unfold twist
  rw [t.rightPartialTrace_restrict p X, w, FusionCategory.rightPartialTrace_comp_right]

/-- A spherical crossed category is modular when its grading is faithful,
the twist satisfies duality and the neutral S-matrix is invertible. -/
structure IsModular : Prop where
  faithful : γ.IsFaithful
  spherical : p.IsSpherical
  ribbon : b.IsRibbon p
  neutral : letI := b.neutralBraided
            (b.neutralRibbon p spherical).IsModular k

theorem isModular_iff (hf : γ.IsFaithful) (hp : p.IsSpherical) (hd : b.TwistDual p) :
    b.IsModular p ↔ (letI := b.neutralBraided; IsMugerNondegenerate (γ.Component 1)) := by
  let := b.neutralBraided
  let := b.neutralBraidedFusion
  rw [← (b.neutralRibbon p hp).isModular_iff_trivialMuger k]
  exact ⟨fun h => h.neutral, fun h => ⟨hf, hp, ⟨b.preservesPivot p hf, hd⟩, h⟩⟩

variable [CharZero k]

/-- Modularity survives gauging with any choice of ribbon. -/
theorem IsModular.gauging [Fintype G] (h : b.IsModular p) :
    letI := b.gaugedFusion
    letI := b.gauging
    ∀ r : RibbonStructure (EquivariantObject G C), r.IsModular k := by
  let := b.gaugedFusion
  let := b.gauging
  intro r
  exact (b.gauging_modular_iff r (b.neutralRibbon p h.spherical)).mpr ⟨h.faithful, h.neutral⟩

end CatLib.CrossedBraiding
