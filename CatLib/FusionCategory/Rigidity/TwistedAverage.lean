/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:28:06 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.AveragingShift

/-! # Averaging morphisms between twisted half-braidings

For tensor functors F and G, an intertwiner P moves a factor F(X)
to the left, changing it to G(X). Translation invariance of the cochain
integral produces an equivariant projection on morphisms. In particular
an inner inverse can be chosen equivariantly.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory DavydovYetter
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]

structure TwistedHalfBraiding (P : D) where
  β (X : C) : P ⊗ F.obj X ≅ G.obj X ⊗ P
  naturality {X Y : C} (f : X ⟶ Y) :
    P ◁ F.map f ≫ (β Y).hom = (β X).hom ≫ G.map f ▷ P
  tensor (X Y : C) :
    (α_ P (F.obj X) (F.obj Y)).hom ≫ P ◁ μ F X Y ≫ (β (X ⊗ Y)).hom =
      (β X).hom ▷ F.obj Y ≫ (α_ _ _ _).hom ≫ G.obj X ◁ (β Y).hom ≫
        (α_ _ _ _).inv ≫ μ G X Y ▷ P
end

namespace TwistedHalfBraiding
section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] {P Q : D}
    (p : TwistedHalfBraiding F G P) (q : TwistedHalfBraiding F G Q)

def Comm (f : P ⟶ Q) : Prop :=
  ∀ X, f ▷ F.obj X ≫ (q.β X).hom = (p.β X).hom ≫ G.obj X ◁ f

def translateHom (f : P ⟶ Q) (X : C) : P ⊗ F.obj X ⟶ Q ⊗ F.obj X :=
  (p.β X).hom ≫ G.obj X ◁ f ≫ (q.β X).inv

theorem natural (f : P ⟶ Q) {X Y : C} (a : X ⟶ Y) :
    P ◁ F.map a ≫ p.translateHom q f Y = p.translateHom q f X ≫ Q ◁ F.map a := by
  apply (cancel_mono (q.β Y).hom).mp
  simp only [translateHom, Category.assoc, Iso.inv_hom_id, Category.comp_id, q.naturality,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc, p.naturality, Category.assoc, whisker_exchange]

theorem shift (f : P ⟶ Q) (Y X : C) :
    ((α_ P (F.obj Y) (F.obj X)).hom ≫ P ◁ μ F Y X ≫
      p.translateHom q f (Y ⊗ X) ≫ Q ◁ δ F Y X ≫ (α_ Q (F.obj Y) (F.obj X)).inv) ≫
      (q.β Y).hom ▷ F.obj X =
    (p.β Y).hom ▷ F.obj X ≫ (α_ _ _ _).hom ≫ G.obj Y ◁ p.translateHom q f X ≫
      (α_ _ _ _).inv := by
  apply (cancel_mono ((α_ (G.obj Y) Q (F.obj X)).hom ≫ G.obj Y ◁ (q.β X).hom ≫
    (α_ _ _ _).inv ≫ μ G Y X ▷ Q)).mp
  simp only [Category.assoc, ← q.tensor, Iso.inv_hom_id_assoc]
  simp only [← whiskerLeft_comp_assoc, δ_μ, whiskerLeft_id, Category.id_comp]
  simp only [translateHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% p.tensor, ← whisker_exchange, ← associator_inv_naturality_right_assoc]
  simp only [← whiskerLeft_comp_assoc]

theorem preserve (f : P ⟶ Q) (h : p.Comm q f) (g : Q ⟶ P) (X : C) :
    (f ▷ F.obj X ≫ q.translateHom p g X) ≫ f ▷ F.obj X =
      p.translateHom q (f ≫ g ≫ f) X := by
  apply (cancel_mono (q.β X).hom).mp
  simp only [translateHom, Category.assoc, h X, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, whiskerLeft_comp]
  rw [← Category.assoc, h X, Category.assoc]

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] [F.Additive] [F.Linear k]
    {P Q : D} {p : TwistedHalfBraiding F G P} {q : TwistedHalfBraiding F G Q}

include k in
theorem equivariant_inner {f : P ⟶ Q} (h : p.Comm q f) (g : Q ⟶ P) (eq : f ≫ g ≫ f = f) :
    ∃ v : Q ⟶ P, q.Comm p v ∧ f ≫ v ≫ f = f := by
  obtain ⟨v,hv⟩ := exists_average k F (q.translateHom p g) (q.natural p g)
  refine ⟨v, fun Y => ?_, ?_⟩
  · have a := (hv.whiskerRight Y).postcomp (p.β Y).hom
    have b := (hv.whiskerLeft (G.obj Y)).precomp (q.β Y).hom
    exact (a.congr (q.shift p g Y)).unique b
  · have a := ((hv.precomp f).postcomp f)
    rw [← Category.assoc]
    apply Averages.unique a
    apply (averages_const k F f).congr
    intro X
    rw [p.preserve q f h g X, eq, translateHom, ← Category.assoc, ← h X, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

end TwistedHalfBraiding
end CatLib
