/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:53:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Generators.Comparison
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Natural transformations from one additive generator -/

@[expose] public section
noncomputable section
namespace CatLib.SumGenerators
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    {X : C} {Y : D}

structure Summand (X : C) where
  obj : C
  r : Retract obj X

def whole (X : C) : Summand X := ⟨X,⟨𝟙 X,𝟙 X,id_comp _⟩⟩

/-- Every object is a finite direct sum of summands of X. -/
def Generator (X : C) := Generates (Summand.obj (X:=X))

namespace Generator

variable (h : Generator X)
include h

theorem ext (F : C ⥤ D) [F.Additive] {T : C} {A : D} {f g : F.obj T ⟶ A}
    (eq : ∀ p : X ⟶ T, F.map p ≫ f = F.map p ≫ g) : f = g := by
  apply Generates.hom_ext h F
  intro i a
  simpa only [← F.map_comp_assoc,i.r.retract_assoc] using
    F.map i.r.i ≫= eq (i.r.r ≫ a)

variable {F G : C ⥤ D} [F.Additive] [G.Additive]

theorem extend (u : F.obj X ⟶ G.obj X)
    (e : ∀ f : X ⟶ X, F.map f ≫ u = u ≫ G.map f) :
    ∃ v : F ⟶ G, v.app X = u := by
  let a (i : Summand X) := F.map i.r.i ≫ u ≫ G.map i.r.r
  have eq (i j : Summand X) (f : i.obj ⟶ j.obj) :
      F.map f ≫ a j = a i ≫ G.map f := by
    have z := F.map i.r.i ≫= e (i.r.r ≫ f ≫ j.r.i) =≫ G.map j.r.r
    simpa only [a,assoc,← F.map_comp_assoc,← G.map_comp,i.r.retract_assoc,
      j.r.retract,comp_id] using z
  refine ⟨Generates.extend h a eq,?_⟩
  simpa only [a,whole,F.map_id,G.map_id,comp_id,id_comp] using Generates.extend_app h a eq (whole X)

theorem extendIso (u : F.obj X ≅ G.obj X)
    (e : ∀ f : X ⟶ X, F.map f ≫ u.hom = u.hom ≫ G.map f) :
    ∃ v : F ≅ G, v.hom.app X = u.hom := by
  have inv (f : X ⟶ X) : G.map f ≫ u.inv = u.inv ≫ F.map f := by
    rw [Iso.eq_inv_comp,← assoc,Iso.comp_inv_eq,e]
  obtain ⟨a,ha⟩ := h.extend u.hom e
  obtain ⟨b,hb⟩ := h.extend u.inv inv
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · ext T
    apply h.ext F
    intro p
    rw [NatTrans.comp_app,NatTrans.id_app,← assoc,a.naturality,assoc,b.naturality,ha,hb,
      u.hom_inv_id_assoc,comp_id]
  ext T
  apply h.ext G
  intro p
  rw [NatTrans.comp_app,NatTrans.id_app,← assoc,b.naturality,assoc,a.naturality,ha,hb,
    u.inv_hom_id_assoc,comp_id]

end Generator
end CatLib.SumGenerators
