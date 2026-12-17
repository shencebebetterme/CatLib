/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:56:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Overlap

/-! # Inserting a vertex between arbitrary blocks of through wires -/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v w v' w'
variable {I : Type u} {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {D : Type v'} [Category.{w'} D] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
open Boundary

/-- A hole with fixed wires on either side, retaining the bracketing. -/
inductive Frame (I : Type u) where
  | hole
  | left (x : Boundary I) (k : Frame I)
  | right (k : Frame I) (x : Boundary I)

namespace Frame
variable {a b x y z : Boundary I}

def plug : Frame I → Boundary I → Boundary I
  | hole, y => y
  | left x k, y => x ⋆ᵇ k.plug y
  | right k x, y => k.plug y ⋆ᵇ x

def place (f : a.obj c ⟶ b.obj c) :
    (k : Frame I) → (k.plug a).obj c ⟶ (k.plug b).obj c
  | hole => f
  | left x k => x.obj c ◁ place f k
  | right k x => place f k ▷ x.obj c

theorem split_place (f : a.obj c ⟶ b.obj c) (h : a.Cancels c F) (k : Frame I) :
    (k.plug a).split c F ≫ k.place (F.obj ∘ c) (conjugate c F f) =
      F.map (k.place c f) ≫ (k.plug b).split c F := by
  induction k with
  | hole =>
    change a.split c F ≫ a.join c F ≫ _ = _
    rw [← Category.assoc,h]
    exact Category.id_comp _
  | left x k ih =>
    simp only [plug,place,split,obj,Category.assoc,tensorHom_comp_whiskerLeft,
      ih,← δ_natural_right_assoc,whiskerLeft_comp_tensorHom]
  | right k x ih =>
    simp only [plug,place,split,obj,Category.assoc,tensorHom_comp_whiskerRight,
      ih,← δ_natural_left_assoc,whiskerRight_comp_tensorHom]

theorem place_join (f : a.obj c ⟶ b.obj c) (h : b.Cancels c F) (k : Frame I) :
    k.place (F.obj ∘ c) (conjugate c F f) ≫ (k.plug b).join c F =
      (k.plug a).join c F ≫ F.map (k.place c f) := by
  induction k with
  | hole =>
    change (a.join c F ≫ F.map f ≫ b.split c F) ≫ b.join c F = _
    rw [Category.assoc,Category.assoc,h,Category.comp_id]
    rfl
  | left x k ih =>
    simp only [plug,place,join,obj,Category.assoc,whiskerLeft_comp_tensorHom_assoc,
      ih,← μ_natural_right,tensorHom_comp_whiskerLeft_assoc]
  | right k x ih =>
    simp only [plug,place,join,obj,Category.assoc,whiskerRight_comp_tensorHom_assoc,
      ih,← μ_natural_left,tensorHom_comp_whiskerRight_assoc]

theorem attach_after (k : Frame I) (f : x.obj c ⟶ (k.plug a).obj c)
    (g : a.obj c ⟶ b.obj c) (h : a.Cancels c F) :
    conjugate c F f ≫ k.place (F.obj ∘ c) (conjugate c F g) =
      conjugate c F (f ≫ k.place c g) := by
  simp only [conjugate,Category.assoc,Functor.map_comp]
  have e := split_place c F g h k
  unfold conjugate at e
  rw [e]

theorem attach_before (k : Frame I) (f : a.obj c ⟶ b.obj c)
    (g : (k.plug b).obj c ⟶ x.obj c) (h : b.Cancels c F) :
    k.place (F.obj ∘ c) (conjugate c F f) ≫ conjugate c F g =
      conjugate c F (k.place c f ≫ g) := by
  have e := place_join c F f h k
  unfold conjugate at e ⊢
  rw [← Category.assoc,e,Functor.map_comp,Category.assoc,Category.assoc]

end Frame
end CatLib.StringDiagram
