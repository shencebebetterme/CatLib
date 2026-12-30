/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:17 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivariantization.Lifts
public import CatLib.CategoryTheory.Dagger.Polar.Sum

/-! # Invariant metrics on equivariant objects

A sum of Gram operators is invariant by permutation of the summands.
Conjugating the equivariance maps by a square root gives a representative
whose transported structure is unitary.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction DaggerCategory

set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

/-- Change coordinates on the underlying object, retaining the given action. -/
def conjugate (X : EquivariantObject G C) {Y : C} (a : X.obj ≅ Y) : EquivariantObject G C where
  obj := Y
  u g := (act C g).mapIso a.symm ≪≫ X.u g ≪≫ a
  mul g h := by
    change (act C g).map ((act C h).map a.inv ≫ (X.u h).hom ≫ a.hom) ≫
      (act C g).map a.inv ≫ (X.u g).hom ≫ a.hom =
      (mulIso C g h).hom.app Y ≫ (act C (g*h)).map a.inv ≫ (X.u (g*h)).hom ≫ a.hom
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
      ← Category.assoc ((act C g).map a.hom),← Functor.map_comp,a.hom_inv_id,
      (act C g).map_id,Category.id_comp,← Category.assoc ((act C g).map (X.u h).hom),
      X.mul,Category.assoc,← Category.assoc,← Category.assoc ((mulIso C g h).hom.app Y)]
    exact congrArg (fun t => t ≫ (X.u (g*h)).hom ≫ a.hom)
      ((mulIso C g h).hom.naturality a.inv)

def conjugateIso (X : EquivariantObject G C) {Y : C} (a : X.obj ≅ Y) :
    X ≅ X.conjugate a :=
  isoMk a fun g => by
    change (X.u g).hom ≫ a.hom =
      (act C g).map a.hom ≫ (act C g).map a.inv ≫ (X.u g).hom ≫ a.hom
    rw [← Category.assoc,← Functor.map_comp,a.hom_inv_id,(act C g).map_id,Category.id_comp]

namespace UnitaryLifts

variable [UnitaryFusionCategory C] [TensorGroupAction ℂ G C] (L : UnitaryLifts G C)
  (X : EquivariantObject G C)

theorem atObject_conjugate {Y : C} (a : X.obj ≅ Y) (g : G) :
    (L.atObject (X.conjugate a) g).hom =
      a.inv ≫ (L.atObject X g).hom ≫ (L.F g).map a.hom := by
  have e := L.naturality (X.conjugateIso a).hom g
  change (L.atObject X g).hom ≫ (L.F g).map a.hom = a.hom ≫ _ at e
  rw [e,Iso.inv_hom_id_assoc]

variable [Fintype G]

/-- Sum of the squared norms of the translates of the original metric. -/
def gram : X.obj ⟶ X.obj :=
  ∑ g, (L.atObject X g).hom ≫ dagger (L.atObject X g).hom

theorem gram_invariant (g : G) :
    (L.atObject X g).hom ≫ (L.F g).map (L.gram X) ≫ dagger (L.atObject X g).hom =
      L.gram X := by
  unfold gram
  rw [Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  let u := (L.comparison g h).app X.obj
  have unit : IsUnitaryIso u := L.comparison_unitary g h X.obj
  have step : (L.atObject X g).hom ≫ (L.F g).map (L.atObject X h).hom =
      (L.atObject X (g*h)).hom ≫ u.hom := L.mul X g h
  rw [Functor.map_comp,(L.unitary g).map,Category.assoc,← dagger_comp,
    ← Category.assoc,step,dagger_comp,unit.dagger_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rfl

theorem conjugate_unitary (a : X.obj ≅ X.obj) (ha : L.gram X = a.hom ≫ dagger a.hom) :
    L.objects (X.conjugate a) := by
  intro g
  apply (cancel_epi (L.atObject (X.conjugate a) g).hom).mp
  rw [Iso.hom_inv_id,atObject_conjugate,dagger_comp,dagger_comp,← (L.unitary g).map,
    Category.assoc,Category.assoc,Category.assoc,← Category.assoc ((L.F g).map a.hom),
    ← Functor.map_comp,← ha,← Category.assoc ((L.F g).map (L.gram X)),
    ← Category.assoc (L.atObject X g).hom,gram_invariant,ha,Category.assoc,
    ← dagger_comp,a.inv_hom_id]
  change a.inv ≫ a.hom ≫ dagger (𝟙 X.obj) = 𝟙 X.obj
  rw [DaggerCategory.dagger_id,Category.comp_id,Iso.inv_hom_id]

/-- Every equivariant object is isomorphic to one with unitary structure maps. -/
theorem exists_representative :
    ∃ Y : EquivariantObject G C, L.objects Y ∧ Nonempty (Y ≅ X) := by
  obtain ⟨a,ha⟩ := CStarCategory.gram_factor (L.atObject X)
  exact ⟨X.conjugate a,L.conjugate_unitary X a ha,⟨(X.conjugateIso a).symm⟩⟩

instance : L.objects.ι.EssSurj where
  mem_essImage X := by
    obtain ⟨Y,h,e⟩ := L.exists_representative X
    exact ⟨⟨Y,h⟩,e⟩

end UnitaryLifts
end CatLib.EquivariantObject
