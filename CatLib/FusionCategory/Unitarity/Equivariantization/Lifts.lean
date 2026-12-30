/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:26 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.Transformations
public import CatLib.TensorCategory.Equivariantization.Abelian
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import CatLib.TensorCategory.Unitary.TensorRepresentatives

/-! # Unitary lifts of a tensor action

Each action functor admits a monoidally isomorphic unitary functor.
The multiplication comparison transported to these functors is
automatically unitary. We keep the original action, so that an object
always carries the original equivariance data.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.Monoidal

set_option backward.isDefEq.respectTransparency false

/-- Pointwise unitary representatives, with comparisons to the given action. -/
structure UnitaryLifts (G : Type*) [Group G] (C : Type*) [Category* C]
    [UnitaryFusionCategory C] [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] where
  /-- The new endofunctors. -/
  F (g : G) : C ⥤ C
  [monoidal (g : G) : (F g).Monoidal]
  [additive (g : G) : (F g).Additive]
  [linear (g : G) : (F g).Linear ℂ]
  /-- The comparisons to the original endofunctors. -/
  e (g : G) : act C g ≅ F g
  [compatible (g : G) : (e g).hom.IsMonoidal]
  /-- The new functors preserve dagger and have unitary structure maps. -/
  unitary (g : G) : Unitary.IsUnitary (F g)

namespace UnitaryLifts
attribute [instance] monoidal additive linear compatible

variable {G C : Type*} [Group G] [Category* C] [UnitaryFusionCategory C]
  [CategoricalGroupAction G C] [TensorGroupAction ℂ G C]

instance : Nonempty (UnitaryLifts G C) := by
  choose F m e h using fun g : G => Unitary.equivalence (act C g)
  exact ⟨{
    F := F
    monoidal := m
    additive := fun g => (h g).2.1
    linear := fun g => (h g).2.2.1
    e := e
    compatible := fun g => (h g).2.2.2.1
    unitary := fun g => (h g).2.2.2.2 }⟩

variable (L : UnitaryLifts G C)

/-- Transport of the action associator in the direction of repeated actions. -/
def comparison (g h : G) : L.F (g * h) ≅ L.F h ⋙ L.F g :=
  (L.e (g * h)).symm ≪≫ (mulIso C g h).symm ≪≫
    Functor.isoWhiskerLeft (act C h) (L.e g) ≪≫ Functor.isoWhiskerRight (L.e h) (L.F g)

instance (g h : G) : (L.comparison g h).hom.IsMonoidal := by
  change NatTrans.IsMonoidal ((L.e (g * h)).inv ≫ (mulIso C g h).inv ≫
    Functor.whiskerLeft (act C h) (L.e g).hom ≫ Functor.whiskerRight (L.e h).hom (L.F g))
  infer_instance

theorem comparison_unitary (g h : G) (X : C) : IsUnitaryIso ((L.comparison g h).app X) :=
  Unitary.unitary_comparison (L.unitary (g * h)) ((L.unitary h).comp (L.unitary g)) _ _

/-- The equivariance isomorphism in the unitary coordinates. -/
def atObject (X : EquivariantObject G C) (g : G) : X.obj ≅ (L.F g).obj X.obj :=
  (X.u g).symm ≪≫ (L.e g).app X.obj

/-- An arrow is equivariant exactly when it intertwines the maps
expressed in the chosen unitary coordinates. -/
theorem comm_iff {X Y : EquivariantObject G C} (f : X.obj ⟶ Y.obj) (g : G) :
    (X.u g).hom ≫ f = (act C g).map f ≫ (Y.u g).hom ↔
      (L.atObject X g).hom ≫ (L.F g).map f = f ≫ (L.atObject Y g).hom := by
  conv_rhs => rw [← cancel_epi (X.u g).hom]
  change _ ↔ (X.u g).hom ≫ ((X.u g).inv ≫ (L.e g).hom.app _) ≫ _ =
    _ ≫ _ ≫ (Y.u g).inv ≫ (L.e g).hom.app _
  rw [Category.assoc,Iso.hom_inv_id_assoc,← NatTrans.naturality,← Category.assoc,
    ← Category.assoc,cancel_mono,Iso.eq_comp_inv,eq_comm]

/-- An equivariant arrow intertwines the isomorphisms in the new coordinates. -/
@[reassoc] theorem naturality {X Y : EquivariantObject G C} (f : X ⟶ Y) (g : G) :
    (L.atObject X g).hom ≫ (L.F g).map f.hom = f.hom ≫ (L.atObject Y g).hom :=
  (L.comm_iff f.hom g).mp (f.comm g)

omit [UnitaryFusionCategory C] [TensorGroupAction ℂ G C] in
private theorem inv_mul (X : EquivariantObject G C) (g h : G) :
    (X.u g).inv ≫ (act C g).map (X.u h).inv =
      (X.u (g*h)).inv ≫ (mulIso C g h).inv.app X.obj := by
  have eq : (act C g).mapIso (X.u h) ≪≫ X.u g =
      (mulIso C g h).app X.obj ≪≫ X.u (g*h) := Iso.ext (X.mul g h)
  exact congrArg Iso.inv eq

/-- The equivariance square expressed using the unitary comparison. -/
theorem mul (X : EquivariantObject G C) (g h : G) :
    (L.atObject X g).hom ≫ (L.F g).map (L.atObject X h).hom =
      (L.atObject X (g*h)).hom ≫ (L.comparison g h).hom.app X.obj := by
  change ((X.u g).inv ≫ (L.e g).hom.app _) ≫ (L.F g).map ((X.u h).inv ≫ (L.e h).hom.app _) =
    ((X.u (g*h)).inv ≫ (L.e (g*h)).hom.app _) ≫ (L.e (g*h)).inv.app _ ≫
      (mulIso C g h).inv.app _ ≫ (L.e g).hom.app _ ≫ (L.F g).map ((L.e h).hom.app _)
  rw [Functor.map_comp,Category.assoc,← NatTrans.naturality_assoc,← Category.assoc,
    inv_mul,Category.assoc,Category.assoc,Iso.hom_inv_id_app_assoc]

/-- Objects whose transported action maps are unitary. -/
def objects : ObjectProperty (EquivariantObject G C) :=
  fun X => ∀ g, IsUnitaryIso (L.atObject X g)

theorem atObject_unit (g : G) : L.atObject (𝟙_ (EquivariantObject G C)) g = εIso (L.F g) :=
  Iso.ext (NatTrans.IsMonoidal.unit (τ := (L.e g).hom))

theorem atObject_tensor (X Y : EquivariantObject G C) (g : G) :
    L.atObject (X ⊗ Y) g =
      (L.atObject X g ⊗ᵢ L.atObject Y g) ≪≫ μIso (L.F g) X.obj Y.obj := by
  apply Iso.ext
  change (((X.u g).inv ⊗ₘ (Y.u g).inv) ≫ μ (act C g) X.obj Y.obj) ≫
      (L.e g).hom.app (X.obj ⊗ Y.obj) =
    (((X.u g).inv ≫ (L.e g).hom.app _) ⊗ₘ ((Y.u g).inv ≫ (L.e g).hom.app _)) ≫ _
  rw [Category.assoc,NatTrans.IsMonoidal.tensor,← Category.assoc,tensorHom_comp_tensorHom]
  rfl

instance : L.objects.IsMonoidal where
  prop_unit := by
    intro g
    rw [atObject_unit]
    exact (L.unitary g).unit
  prop_tensor X Y hx hy := by
    intro g
    rw [atObject_tensor]
    exact ((hx g).tensor (hy g)).trans ((L.unitary g).tensor X.obj Y.obj)

end UnitaryLifts
end CatLib.EquivariantObject
