/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:16:31 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.Scalars
public import Mathlib.Algebra.Category.Grp.Basic

/-! # General linear points and their representations

For C = sVec the test objects are finite-dimensional supercommutative
algebras. We use all morphisms of such algebras. In particular the
actions are required to be natural over algebras with odd variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The general linear functor of points of V. -/
def generalLinear (V : C) : CommMon C ⥤ GrpCat.{v} where
  obj A := GrpCat.of (Aut ((free A).obj V))
  map u := GrpCat.ofHom (changeAut u V)
  map_id _ := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro g; exact (changeAut_id g)
  map_comp u v := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro g; exact (changeAut_trans u v g).symm

/-- Representations of a group-valued functor on commutative algebras.
The action on V over A is an action by A-linear maps on V ⊗ A. -/
structure Rep (G : CommMon C ⥤ GrpCat.{v}) where
  V : C
  act (A : CommMon C) : G.obj A → ((free A).obj V ⟶ (free A).obj V)
  one (A : CommMon C) : act A 1 = 𝟙 _
  mul (A : CommMon C) (g h : G.obj A) : act A (g * h) = act A h ≫ act A g
  natural {A B : CommMon C} (u : A ⟶ B) (g : G.obj A) :
    change u (act A g) = act B (G.map u g)

namespace Rep
variable {G : CommMon C ⥤ GrpCat.{v}}

/-- Each point acts by an automorphism, with inverse the action of its inverse point. -/
def action (P : Rep G) (A : CommMon C) : G.obj A →* Aut ((free A).obj P.V) where
  toFun g := .of ⟨P.act A g, P.act A g⁻¹,
    by rw [← P.mul, inv_mul_cancel, P.one], by rw [← P.mul, mul_inv_cancel, P.one]⟩
  map_one' := Aut.ext (Iso.ext (P.one A))
  map_mul' g h := Aut.ext (Iso.ext (P.mul A g h))

/-- All points act equivariantly after extending scalars. -/
@[ext] structure Hom (P Q : Rep G) where
  hom : P.V ⟶ Q.V
  comm (A : CommMon C) (g : G.obj A) :
    P.act A g ≫ (free A).map hom = (free A).map hom ≫ Q.act A g

instance : Category (Rep G) where
  Hom := Hom
  id _ := ⟨𝟙 _, by intros; simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun A x => by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, f.comm, Category.assoc, g.comm,
      Category.assoc]⟩

/-- The forgetful functor to the original symmetric category. -/
@[simps] def forget (G : CommMon C ⥤ GrpCat.{v}) : Rep G ⥤ C where
  obj P := P.V
  map f := f.hom

instance : (forget G).Faithful where
  map_injective h := Hom.ext h

@[simp] theorem comp_hom {P Q R : Rep G} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp] theorem id_hom (P : Rep G) : (𝟙 P : P ⟶ P).hom = 𝟙 P.V := rfl

/-- The inverse to an equivariant isomorphism is equivariant. -/
def isoMk {P Q : Rep G} (e : P.V ≅ Q.V)
    (h : ∀ (A : CommMon C) (g : G.obj A),
      P.act A g ≫ (free A).map e.hom = (free A).map e.hom ≫ Q.act A g) : P ≅ Q where
  hom := ⟨e.hom,h⟩
  inv := ⟨e.inv, fun A g => by
    apply (cancel_epi ((free A).map e.hom)).mp
    rw [← Category.assoc, ← h, Category.assoc, ← CategoryTheory.Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

end Rep

/-- The tautological representation of GL(V). -/
def defining (V : C) : Rep (generalLinear V) where
  V := V
  act A g := (show Aut ((free A).obj V) from g).asIso.hom
  one _ := rfl
  mul _ _ _ := rfl
  natural _ _ := rfl

end CatLib.Supergroup
