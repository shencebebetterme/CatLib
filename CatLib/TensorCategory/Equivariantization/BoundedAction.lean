/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:37:45 +08:00
-/
module

public import CatLib.CategoryTheory.BoundedDerivedShift
public import CatLib.CategoryTheory.Monoidal.Polyad.Group
public import CatLib.TensorCategory.Equivariantization.Abelian

/-! # The action of a group on a bounded derived category

The action on `Dᵇ(C)` uses the derived functors of the original
autoequivalences and the derived comparison isomorphisms. It extends
any coherent action on an abelian category, including strict actions.
The construction uses the action-type polyad on the one-object category
of the group to retain the comparison along a specified product equality.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Category Limits DerivedCategory

set_option backward.isDefEq.respectTransparency false

namespace CategoricalGroupAction
open MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

universe w
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

/-- The comparison `T g (T h X) ≅ T i X` along a specified product equality. -/
def productIso (C : Type*) [Category* C] [CategoricalGroupAction G C]
    (g h : G) {i : G} (p : g * h = i) : act C h ⋙ act C g ≅ act C i :=
  mulIso C g h ≪≫ eqToIso (congrArg (act C) p)

theorem productIso_app (g h : G) {i : G} (p : g * h = i) (X : C) :
    (productIso C g h p).hom.app X =
      (mulIso C g h).hom.app X ≫ eqToHom (congrArg (fun j => (act C j).obj X) p) := by
  subst i
  rfl

private theorem discrete_eq {g h : G} (p : g = h)
    (f : Discrete.mk g ⟶ Discrete.mk h) (X : C) :
    f ⊵ₗ X = eqToHom (congrArg (fun j => (act C j).obj X) p) := by
  subst h
  rw [Subsingleton.elim f (𝟙 _), id_actionHomLeft]
  rfl

theorem productIso_left (g : G) (X : C) :
    (productIso C 1 g (one_mul g)).hom.app X = (oneIso G C).hom.app ((act C g).obj X) := by
  apply (cancel_epi ((mulIso C 1 g).inv.app X)).mp
  rw [productIso_app, Iso.inv_hom_id_app_assoc,
    ← discrete_eq (one_mul g) (λ_ (Discrete.mk g)).hom]
  exact leftUnitor_actionHom (Discrete.mk g) X

theorem productIso_right (g : G) (X : C) :
    (productIso C g 1 (mul_one g)).hom.app X = (act C g).map ((oneIso G C).hom.app X) :=
  (productIso_app _ _ _ X).trans (map_oneIso g X).symm

theorem productIso_assoc (g h i : G) {gh hi ghi : G} (p : g * h = gh) (q : h * i = hi)
    (s : g * hi = ghi) (r : gh * i = ghi) (X : C) :
    (act C g).map ((productIso C h i q).hom.app X) ≫ (productIso C g hi s).hom.app X =
      (productIso C g h p).hom.app ((act C i).obj X) ≫ (productIso C gh i r).hom.app X := by
  subst gh hi
  subst s
  simpa only [productIso_app, eqToHom_refl, comp_id] using mulIso_assoc g h i X

variable (G C) [Abelian C] [HasDerivedCategory.{w} C]

set_option maxHeartbeats 800000 in
/-- A group action on complexes and on their localization, encoded
by a polyad with fiber `Dᵇ(C)` at the unique object of `SingleObj G`. -/
def boundedPolyad : Polyad (fun _ : SingleObj G => Bounded C) where
  F g := BoundedDerived.map (act C (G := G) g)
  unit _ := (BoundedDerived.unit (oneIso G C)).inv
  mul g h _ p := (BoundedDerived.comp (productIso C (G := G) g h p)).hom
  left g X := by
    apply ObjectProperty.hom_ext
    change (DerivedCoherence.unit (oneIso G C)).inv.app _ ≫
      (DerivedCoherence.comp (productIso C 1 g (one_mul g))).hom.app X.obj = 𝟙 _
    rw [DerivedCoherence.unit_left (oneIso G C) _ (productIso_left g), Iso.inv_hom_id_app]
  right g X := by
    apply ObjectProperty.hom_ext
    change (act C (G := G) g).mapDerivedCategory.map
      ((DerivedCoherence.unit (oneIso G C)).inv.app X.obj) ≫
      (DerivedCoherence.comp (productIso C g 1 (mul_one g))).hom.app X.obj = 𝟙 _
    erw [DerivedCoherence.unit_right (oneIso G C) _ (productIso_right g),
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  assoc g h i _ _ _ p q s r X := ObjectProperty.hom_ext _
    (DerivedCoherence.assoc _ _ _ _ (productIso_assoc (G := G) g h i p q s r) X.obj)

/-- All comparisons of the derived polyad are invertible. -/
theorem boundedPolyad_actionType : (boundedPolyad G C).ActionType := by
  constructor
  · intro i X
    exact inferInstanceAs (IsIso ((BoundedDerived.unit (oneIso G C)).inv.app X))
  · intro i j k g h l p X
    exact inferInstanceAs (IsIso ((BoundedDerived.comp (productIso C (G := G) g h p)).hom.app X))

/-- The coherent action of `G` on `Dᵇ(C)` induced from its action on `C`. -/
@[instance_reducible] def boundedAction : CategoricalGroupAction G (Bounded C) :=
  (boundedPolyad_actionType G C).action

end CategoricalGroupAction
end CatLib
