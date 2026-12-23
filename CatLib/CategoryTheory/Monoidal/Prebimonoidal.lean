/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:50:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Connected

/-! # Prebimonoidal compatibility and the four-wire crossing -/

@[expose] public section
namespace CatLib.Prebimonoidal
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

variable {B X B' X' : C} (A Y : C)

/-- The middle two wires may undergo an arbitrary morphism. -/
def middle (y : B ⊗ X ⟶ X' ⊗ B') : (A ⊗ B) ⊗ (X ⊗ Y) ⟶ (A ⊗ X') ⊗ (B' ⊗ Y) :=
  (α_ A B (X ⊗ Y)).hom ≫ A ◁ (α_ B X Y).inv ≫ A ◁ (y ▷ Y) ≫
    A ◁ (α_ X' B' Y).hom ≫ (α_ A X' (B' ⊗ Y)).inv

variable (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]

def conjugate (y : B ⊗ X ⟶ X' ⊗ B') :
    F.obj B ⊗ F.obj X ⟶ F.obj X' ⊗ F.obj B' :=
  μ F B X ≫ F.map y ≫ δ F X' B'

/-- The defining diagram of McCurdy–Street, §2, for one choice of the
four objects. Naturality and braid equations can be imposed separately. -/
def Compatible (y : B ⊗ X ⟶ X' ⊗ B')
    (z : F.obj B ⊗ F.obj X ⟶ F.obj X' ⊗ F.obj B') : Prop :=
  (δ F A B ⊗ₘ δ F X Y) ≫ middle (F.obj A) (F.obj Y) z ≫ (μ F A X' ⊗ₘ μ F B' Y) =
    conjugate F (middle A Y y)

open StringDiagram StringDiagram.Boundary StringDiagram.Diagram

/-- Proposition 3.10. The diagram uses four identity boxes separating
single wires from pairs. Transport turns these boxes into the two splits
and two joins. The result needs no equations on the middle morphism. -/
theorem compatible_conjugate [IsSeparableFrobenius F] (y : B ⊗ X ⟶ X' ⊗ B') :
    Compatible A Y F y (conjugate F y) := by
  let t := backward (box (wire (X ⊗ Y)) (wire X ⋆ᵇ wire Y))
    (box (wire B ⋆ᵇ wire X) (wire X' ⋆ᵇ wire B'))
  let u := forward (box (wire (A ⊗ B)) (wire A ⋆ᵇ wire B))
    (reframe (.refl _) (.assoc _ _ _) t)
  let v := reframe (.refl _) (Move.assoc _ _ _).symm u
  let w := after (.right .hole (wire B' ⋆ᵇ wire Y)) v
    (box (wire A ⋆ᵇ wire X') (wire (A ⊗ X')))
  let s := after (.left (wire (A ⊗ X')) .hole) w
    (box (wire B' ⋆ᵇ wire Y) (wire (B' ⊗ Y)))
  have ht : t.Connected := Glued.backward (.wire _) (.box ..) (.box ..)
  have hu : u.Connected := Glued.forward (.wire _) (.box ..) (.reframe _ _ ht)
  have hw : w.Connected := Glued.after (.pair (.wire _) (.wire _)) (.reframe _ _ hu) (.box ..)
  have hs : s.Connected := Glued.after (.pair (.wire _) (.wire _)) hw (.box ..)
  have e := hs.preserved id F (show s.Label id from (((𝟙 _,(𝟙 _,y)),𝟙 _),𝟙 _))
  simp only [s,w,v,u,t,value,transport,Move.iso,Frame.plug,Frame.place,Boundary.conjugate,
    obj,join,Boundary.split,Function.comp_apply,id_eq,Iso.refl_hom,Iso.symm_hom,
    Functor.map_id,id_tensorHom_id,id_whiskerRight,whiskerLeft_id,
    Category.id_comp,Category.comp_id,Category.assoc] at e
  simp only [whiskerLeft_comp,Category.assoc] at e
  unfold Compatible
  refine Eq.trans ?_ e
  simp only [middle,conjugate,tensorHom_def,Category.assoc]
  monoidal

theorem conjugate_outer {L M N P : C} (f : L ⟶ B) (g : M ⟶ X) (y : B ⊗ X ⟶ X' ⊗ B')
    (r : X' ⟶ N) (s : B' ⟶ P) :
    (F.map f ⊗ₘ F.map g) ≫ conjugate F y ≫ (F.map r ⊗ₘ F.map s) =
      conjugate F ((f ⊗ₘ g) ≫ y ≫ (r ⊗ₘ s)) := by
  simp only [conjugate,Functor.map_comp,Category.assoc,μ_natural_assoc,δ_natural]

theorem conjugate_comp (G : D ⥤ E) [G.LaxMonoidal] [G.OplaxMonoidal]
    (y : B ⊗ X ⟶ X' ⊗ B') : conjugate G (conjugate F y) = conjugate (F ⋙ G) y := by
  simp only [conjugate,comp_μ,comp_δ,Functor.comp_map,Functor.map_comp,Category.assoc]

variable {A Y F}

/-- Proposition 3.9, pointwise for arbitrary families of switches. -/
theorem Compatible.comp {G : D ⥤ E} [G.LaxMonoidal] [G.OplaxMonoidal]
    {y : B ⊗ X ⟶ X' ⊗ B'} {z : F.obj B ⊗ F.obj X ⟶ F.obj X' ⊗ F.obj B'}
    {a : G.obj (F.obj B) ⊗ G.obj (F.obj X) ⟶ G.obj (F.obj X') ⊗ G.obj (F.obj B')}
    (h : Compatible A Y F y z) (j : Compatible (F.obj A) (F.obj Y) G z a) :
    Compatible A Y (F ⋙ G) y a := by
  unfold Compatible at *
  simp only [comp_δ,comp_μ,Functor.comp_obj,← tensorHom_comp_tensorHom,Category.assoc]
  rw [← Category.assoc (middle ..),← Category.assoc (δ G .. ⊗ₘ δ G ..),j,
    conjugate_outer,h,conjugate_comp]

end CatLib.Prebimonoidal
