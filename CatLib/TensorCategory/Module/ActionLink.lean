/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:07:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-! # Intertwining a single acting object

A link compares translation by an object before and after a functor.
Compatibility with a morphism is the naturality square for that
morphism. Tensoring two links uses the associators of the two actions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Category
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {E : M ⥤ N} {X Y Z W : C}

structure ActionLink (E : M ⥤ N) (X : C) where
  app (m : M) : X ⊙ₗ E.obj m ≅ E.obj (X ⊙ₗ m)
  natural {m n : M} (f : m ⟶ n) :
    X ⊴ₗ E.map f ≫ (app n).hom = (app m).hom ≫ E.map (X ⊴ₗ f)

namespace ActionLink
attribute [reassoc] natural

def ofIso (a : E ⋙ actionLeft N X ≅ actionLeft M X ⋙ E) : ActionLink E X :=
  ⟨a.app,fun f => a.hom.naturality f⟩

def unit (E : M ⥤ N) : ActionLink E (𝟙_ C) where
  app m := λₗ[C] (E.obj m) ≪≫ E.mapIso (λₗ[C] m).symm
  natural f := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,unit_actionHomRight,assoc,
      Iso.inv_hom_id_assoc,← E.map_comp]

def mul (P : ActionLink E X) (Q : ActionLink E Y) : ActionLink E (X ⊗ Y) where
  app m := αₗ X Y (E.obj m) ≪≫ (actionLeft N X).mapIso (Q.app m) ≪≫
    P.app (Y ⊙ₗ m) ≪≫ E.mapIso (αₗ X Y m).symm
  natural {m n} f := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,tensor_actionHomRight,assoc,
      Iso.inv_hom_id_assoc]
    change _ ≫ X ⊴ₗ Y ⊴ₗ E.map f ≫ X ⊴ₗ (Q.app n).hom ≫ _ =
      _ ≫ X ⊴ₗ (Q.app m).hom ≫ _ ≫ _ ≫ _
    rw [← actionHomRight_comp_assoc,Q.natural,actionHomRight_comp,assoc,P.natural_assoc]
    simp only [← E.map_comp,Iso.inv_hom_id_assoc]

theorem mul_hom (P : ActionLink E X) (Q : ActionLink E Y) (m : M) :
    ((P.mul Q).app m).hom = (αₗ X Y (E.obj m)).hom ≫ X ⊴ₗ (Q.app m).hom ≫
      (P.app (Y ⊙ₗ m)).hom ≫ E.map (αₗ X Y m).inv := rfl

def Lifts (P : ActionLink E X) (Q : ActionLink E Y) (f : X ⟶ Y) : Prop :=
  ∀ m, f ⊵ₗ E.obj m ≫ (Q.app m).hom = (P.app m).hom ≫ E.map (f ⊵ₗ m)

def FullPair (P : ActionLink E X) (Q : ActionLink E Y) : Prop := ∀ f, P.Lifts Q f

variable {P : ActionLink E X} {Q : ActionLink E Y} {R : ActionLink E Z} {f : X ⟶ Y}

theorem lift_id (P : ActionLink E X) : P.Lifts P (𝟙 _) := by
  intro m
  simp

theorem Lifts.comp {g : Y ⟶ Z} (h : P.Lifts Q f) (q : Q.Lifts R g) : P.Lifts R (f ≫ g) := by
  intro m
  rw [comp_actionHomLeft,comp_actionHomLeft,assoc,q,← assoc,h,assoc,E.map_comp]

theorem Lifts.right (h : P.Lifts Q f) (R : ActionLink E Z) :
    (P.mul R).Lifts (Q.mul R) (f ▷ Z) := by
  intro m
  simp only [mul_hom,whiskerRight_actionHomLeft,assoc,Iso.inv_hom_id_assoc,← E.map_comp]
  rw [← action_exchange_assoc,← assoc (_ ⊵ₗ E.obj _),h,assoc,← E.map_comp]

theorem Lifts.left (h : P.Lifts Q f) (R : ActionLink E Z) :
    (R.mul P).Lifts (R.mul Q) (Z ◁ f) := by
  intro m
  simp only [mul_hom,whiskerLeft_actionHomLeft,← E.map_comp,assoc,Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc,h,actionHomRight_comp,assoc,R.natural_assoc]
  simp only [← E.map_comp]

theorem Lifts.inv {a : X ≅ Y} (h : P.Lifts Q a.hom) : Q.Lifts P a.inv := by
  intro m
  apply (cancel_epi (a.hom ⊵ₗ E.obj m)).mp
  rw [← assoc,hom_inv_actionHomLeft,id_comp,← assoc,h,assoc,← E.map_comp,
    hom_inv_actionHomLeft,E.map_id,comp_id]

theorem unit_hom (m : M) : ((unit (C:=C) E).app m).hom =
    (λₗ[C] (E.obj m)).hom ≫ E.map (λₗ[C] m).inv := rfl

theorem left_unit (P : ActionLink E X) :
    ((unit E).mul P).Lifts P (λ_ X).hom := by
  intro m
  simp only [leftUnitor_actionHom,mul_hom,unit_hom,unit_actionHomRight,assoc,
    Iso.inv_hom_id_assoc,← E.map_comp,Iso.inv_hom_id,E.map_id,comp_id]

theorem right_unit (P : ActionLink E X) :
    (P.mul (unit E)).Lifts P (ρ_ X).hom := by
  intro m
  simp only [rightUnitor_actionHom,mul_hom,unit_hom,actionHomRight_comp,assoc,
    natural_assoc,← E.map_comp,Iso.inv_hom_id_assoc]
  simp only [← actionHomRight_comp,Iso.inv_hom_id,actionHomRight_id,E.map_id,comp_id]

theorem reassoc_link (P : ActionLink E X) (Q : ActionLink E Y) (R : ActionLink E Z) :
    ((P.mul Q).mul R).Lifts (P.mul (Q.mul R)) (α_ X Y Z).hom := by
  intro m
  simp only [actionAssociator_hom,mul_hom,actionHomRight_comp,tensor_actionHomRight,
    assoc,Iso.inv_hom_id_assoc,actionHomRight_inv_hom_assoc,natural_assoc,← E.map_comp]

theorem Lifts.tensor {g : Z ⟶ W} {S : ActionLink E W} (h : P.Lifts Q f) (t : R.Lifts S g) :
    (P.mul R).Lifts (Q.mul S) (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (h.right R).comp (t.left Q)

variable [ExactPairing X X]

def Dual (P : ActionLink E X) : Prop :=
  ∀ m, X ⊴ₗ (P.app m).hom ≫ (P.app (X ⊙ₗ m)).hom ≫
    E.map ((actionDualAdjunction M X X).counit.app m) =
      (actionDualAdjunction N X X).counit.app (E.obj m)

theorem Dual.cap (h : P.Dual) : (P.mul P).Lifts (unit E) (ε_ X X) := by
  intro m
  apply (cancel_epi (αₗ X X (E.obj m)).inv).mp
  apply (cancel_mono (E.map (λₗ[C] m).hom)).mp
  simp only [mul_hom,unit_hom,assoc,Iso.inv_hom_id_assoc,← E.map_comp,Iso.inv_hom_id,
    E.map_id,comp_id]
  exact (h m).symm

theorem Dual.unit_eq (h : P.Dual) (m : M) :
    (actionDualAdjunction N X X).unit.app (E.obj m) ≫ X ⊴ₗ (P.app m).hom ≫
      (P.app (X ⊙ₗ m)).hom = E.map ((actionDualAdjunction M X X).unit.app m) := by
  let a := actionDualAdjunction M X X
  let b := actionDualAdjunction N X X
  let F := actionLeft M X
  let G := actionLeft N X
  rw [← assoc,← Iso.eq_comp_inv]
  change (b.homEquiv (E.obj m) (E.obj (F.obj m))) (P.app m).hom = _
  rw [← Equiv.eq_symm_apply,b.homEquiv_counit]
  change _ = G.map (E.map (a.unit.app m) ≫ (P.app (F.obj m)).inv) ≫ b.counit.app _
  rw [G.map_comp,assoc,← h]
  change _ = G.map (E.map (a.unit.app m)) ≫ G.map (P.app (F.obj m)).inv ≫
    G.map (P.app (F.obj m)).hom ≫ (P.app _).hom ≫ E.map (a.counit.app _)
  erw [← G.map_comp_assoc (P.app (F.obj m)).inv,Iso.inv_hom_id,G.map_id,id_comp,P.natural_assoc,← E.map_comp,
    a.left_triangle_components,E.map_id,comp_id]
  rfl

theorem Dual.cup (h : P.Dual) : (unit E).Lifts (P.mul P) (η_ X X) := by
  intro m
  apply (cancel_epi (λₗ[C] (E.obj m)).inv).mp
  apply (cancel_mono (E.map (αₗ X X m).hom)).mp
  simp only [mul_hom,unit_hom,assoc,Iso.inv_hom_id_assoc,← E.map_comp,Iso.inv_hom_id,
    E.map_id,comp_id]
  rw [← assoc,← assoc,assoc (λₗ[C] (E.obj m)).inv]
  exact h.unit_eq m

theorem Dual.slide (h : P.Dual) (Q : ActionLink E Y) (R : ActionLink E Z) :
    (P.mul Q).FullPair R ↔ Q.FullPair (P.mul R) := by
  let e := tensorLeftHomEquiv Y X X Z
  constructor
  · intro a f
    obtain ⟨g,rfl⟩ := e.surjective f
    exact (left_unit Q).inv.comp ((h.cup.right Q).comp
      ((reassoc_link P P Q).comp ((a g).left P)))
  · intro a f
    obtain ⟨g,rfl⟩ := e.symm.surjective f
    exact ((a g).left P).comp ((reassoc_link P P R).inv.comp
      ((h.cap.right R).comp (left_unit R)))

end ActionLink
end CatLib
