/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:05:42 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization

/-! # Multiplication and unit identities for a group action

We express the action pentagon and triangle using the comparison maps
`γ(g,h) : T g ∘ T h ≅ T (g*h)`. This also recovers the unit condition
for every equivariant object from its multiplication condition.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

namespace CategoricalGroupAction

private theorem discrete_action_eq {i j : G} (h : i = j)
    (f : Discrete.mk i ⟶ Discrete.mk j) (X : C) :
    f ⊵ₗ X = eqToHom (congrArg (fun t => (act C t).obj X) h) := by
  subst j
  rw [Subsingleton.elim f (𝟙 _), id_actionHomLeft]
  rfl

/-- The two composites `T g (T h (T i X)) ⟶ T (g*h*i) X` agree. -/
@[reassoc] theorem mulIso_assoc (g h i : G) (X : C) :
    (act C g).map ((mulIso C h i).hom.app X) ≫ (mulIso C g (h * i)).hom.app X =
      (mulIso C g h).hom.app ((act C i).obj X) ≫ (mulIso C (g*h) i).hom.app X ≫
        eqToHom (congrArg (fun t => (act C t).obj X) (mul_assoc g h i)) := by
  have e : eqToHom (congrArg (fun t => (act C t).obj X) (mul_assoc g h i)) ≫
      (mulIso C g (h*i)).inv.app X ≫ (act C g).map ((mulIso C h i).inv.app X) =
      (mulIso C (g*h) i).inv.app X ≫ (mulIso C g h).inv.app ((act C i).obj X) := by
    rw [← discrete_action_eq (mul_assoc g h i)
      (α_ (Discrete.mk g) (Discrete.mk h) (Discrete.mk i)).hom]
    exact associator_actionHom (Discrete.mk g) (Discrete.mk h) (Discrete.mk i) X
  apply (cancel_mono ((mulIso C g (h*i)).inv.app X ≫
    (act C g).map ((mulIso C h i).inv.app X))).mp
  simp only [Category.assoc, e, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
    ← Functor.map_comp]
  exact (act C g).map_id _

/-- The comparison `γ(g,1)` agrees with applying `T g` to the action unitor. -/
theorem map_oneIso (g : G) (X : C) :
    (act C g).map ((oneIso G C).hom.app X) = (mulIso C g 1).hom.app X ≫
      eqToHom (congrArg (fun t => (act C t).obj X) (mul_one g)) := by
  apply (cancel_epi ((mulIso C g 1).inv.app X)).mp
  rw [Iso.inv_hom_id_app_assoc, ← discrete_action_eq (mul_one g) (ρ_ (Discrete.mk g)).hom]
  exact (rightUnitor_actionHom (Discrete.mk g) X).symm

/-- Transport a family of maps `T i X ⟶ Y` along an equality of indices. -/
@[reassoc] theorem eqToHom_comp {i j : G} (h : i = j) {X Y : C}
    (v : ∀ t : G, (act C t).obj X ⟶ Y) :
    eqToHom (congrArg (fun t => (act C t).obj X) h) ≫ v j = v i := by
  subst j
  simp

end CategoricalGroupAction

open CategoricalGroupAction

/-- The action of `1` on an equivariant object is forced by its multiplication axiom. -/
@[simp] theorem EquivariantObject.u_one (X : EquivariantObject G C) :
    (X.u 1).hom = (oneIso G C).hom.app X.obj := by
  apply (act C (1 : G)).map_injective
  apply (cancel_mono (X.u 1).hom).mp
  rw [X.mul, map_oneIso, Category.assoc,
    CategoricalGroupAction.eqToHom_comp (mul_one (1 : G)) (fun g => (X.u g).hom)]

end CatLib
