/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:52:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitLift

/-! # Semimonoidal categories and strong multiplicative functors

The target of the functor on categories of units in Kock,
[*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349), 3.18.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe v u

/-- Bundled categories with an associative tensor, with no unit chosen. -/
structure MultiplicativeCat where
  C : Cat.{v,u}
  A : TensorReassociation C
  [coherent : A.Coherent]

attribute [instance] MultiplicativeCat.coherent

namespace TensorReassociation.Comparison
variable {C H K : Type*} [Category* C] [Category* H] [Category* K]
  {A : TensorReassociation C} {D : TensorReassociation H} {E : TensorReassociation K}
  {F : C ⥤ H} {G : H ⥤ K}

@[ext] theorem ext {p q : A.Comparison D F} (h : ∀ X Y, (p.μ X Y).hom = (q.μ X Y).hom) :
    p = q := by
  have hm : p.μ = q.μ := funext fun X => funext fun Y => Iso.ext (h X Y)
  cases p
  cases q
  congr

/-- The identity tensor comparison. -/
def identity (A : TensorReassociation C) : A.Comparison A (𝟭 C) where
  μ _ _ := Iso.refl _
  natural _ _ := by simp
  assoc _ _ _ := by
    simp only [Iso.refl_hom, Functor.id_obj, Functor.id_map, left, right, A.map_id,
      Category.id_comp, Category.comp_id]

/-- The identity comparison fixes every multiplication. -/
theorem identity_saavedraMap {I : C} (S : A.Saavedra I) :
    (identity A).SaavedraMap S S (Iso.refl _) := by
  simp [SaavedraMap, imageMul, identity, A.map_id]

/-- Semigroup compatibility is stable under composition. -/
theorem SaavedraMap.comp {p : A.Comparison D F} {q : D.Comparison E G} {I : C} {J : H} {L : K}
    {S : A.Saavedra I} {T : D.Saavedra J} {R : E.Saavedra L}
    {e : J ≅ F.obj I} {d : L ≅ G.obj J} (h : p.SaavedraMap S T e) (k : q.SaavedraMap T R d) :
    (p.comp q).SaavedraMap S R (d ≪≫ G.mapIso e) := by
  simp only [SaavedraMap, imageMul, Comparison.comp, Iso.trans_hom, Functor.mapIso_hom,
    Functor.comp_obj, Functor.comp_map] at h k ⊢
  rw [← Category.assoc, k, Category.assoc, Category.assoc, ← G.map_comp, h, G.map_comp,
    G.map_comp, ← Category.assoc (q.μ J J).hom, ← q.natural, Category.assoc,
    ← Category.assoc, E.map_comp, Category.assoc]

variable [A.Coherent]

/-- The strict identity lift. -/
def Lift.identity (A : TensorReassociation C) [A.Coherent] : (identity A).Lift where
  obj U := U.unit
  map f := f.property
  tensor _ _ := LR.Compatible.id _

end TensorReassociation.Comparison

namespace MultiplicativeCat
open TensorReassociation

/-- Strong multiplicative functors, without a unit comparison. -/
structure Hom (X Y : MultiplicativeCat.{v,u}) where
  F : X.C ⥤ Y.C
  p : X.A.Comparison Y.A F

variable {X Y : MultiplicativeCat.{v,u}}

theorem Hom.ext {f g : Hom X Y} (h : f.F = g.F)
    (hp : ∀ U V, (f.p.μ U V).hom ≫ eqToHom (congrArg (fun R => R.obj (X.A.tensor U V)) h) =
      eqToHom (congrArg (fun R => Y.A.tensor (R.obj U) (R.obj V)) h) ≫ (g.p.μ U V).hom) :
    f = g := by
  cases f
  cases g
  dsimp only at h hp
  subst_vars
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hp
  congr
  exact Comparison.ext hp

instance : Category MultiplicativeCat.{v,u} where
  Hom := Hom
  id X := ⟨𝟭 _, .identity X.A⟩
  comp f g := ⟨f.F ⋙ g.F, f.p.comp g.p⟩
  id_comp f := by
    refine Hom.ext ?_ ?_
    · rfl
    intro U V
    change ((f.p.μ U V).hom ≫ f.F.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ (f.p.μ U V).hom
    simp
  comp_id f := by
    refine Hom.ext ?_ ?_
    · rfl
    intro U V
    change (𝟙 _ ≫ (f.p.μ U V).hom) ≫ 𝟙 _ = 𝟙 _ ≫ (f.p.μ U V).hom
    simp
  assoc f g h := by
    refine Hom.ext ?_ ?_
    · rfl
    intro U V
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Comparison.comp, Iso.trans_hom,
      Functor.comp_obj, Functor.comp_map, Functor.mapIso_hom, Functor.map_comp, Category.assoc]

/-- The category of units with its tensor product. -/
def units (X : MultiplicativeCat.{v,u}) : MultiplicativeCat.{v,max u v} where
  C := Cat.of X.A.LRUnit
  A := LRUnit.tensorReassociation X.A
  coherent := inferInstanceAs ((LRUnit.tensorReassociation X.A).Coherent)

/-- The strict map from the category of units. -/
def unitProjection (X : MultiplicativeCat.{v,max u v}) : X.units ⟶ X :=
  ⟨LRUnit.forget X.A, LRUnit.forgetComparison X.A⟩

/-- A lift as a morphism of multiplicative categories. -/
def Hom.onUnits (f : X ⟶ Y) (L : f.p.Lift) : X.units ⟶ Y.units := ⟨L.functor, L.comparison⟩


theorem onUnits_id (X : MultiplicativeCat.{v,u}) (L : (Comparison.identity X.A).Lift) :
    Hom.onUnits (𝟙 X) L = 𝟙 X.units := by
  rw [Subsingleton.elim L (Comparison.Lift.identity X.A)]
  refine Hom.ext ?_ ?_
  · rfl
  intro U V
  exact @Subsingleton.elim _ (inferInstanceAs
    (Subsingleton ((LRUnit.tensorReassociation X.A).tensor U V ⟶
      (LRUnit.tensorReassociation X.A).tensor U V))) _ _

theorem onUnits_comp {Z : MultiplicativeCat.{v,u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : f.p.Lift) (M : g.p.Lift) (N : (f ≫ g).p.Lift) :
    Hom.onUnits (f ≫ g) N = Hom.onUnits f L ≫ Hom.onUnits g M := by
  rw [Subsingleton.elim N (L.comp M)]
  refine Hom.ext ?_ ?_
  · rfl
  intro U V
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton
    ((LRUnit.tensorReassociation Z.A).tensor ((L.comp M).functor.obj U) ((L.comp M).functor.obj V)
      ⟶ (L.comp M).functor.obj ((LRUnit.tensorReassociation X.A).tensor U V)))) _ _

end MultiplicativeCat
end CatLib
