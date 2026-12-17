/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:00:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Syntax

/-! # Preservation of connected planar contractions

McCurdy–Street, Theorems 3.1 and 3.3, forward implications in the
four-construction presentation. A join is permitted along any nonempty
word in the separable case and along just one wire in the general case.
-/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v w v' w'
variable {I : Type u} {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {D : Type v'} [Category.{w'} D] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
open Boundary
namespace Diagram

/-- A contraction tree with a specified condition on shared words.
Each step joins two already contracted pieces. -/
inductive Glued (ok : Boundary I → Prop) :
    {a b : Boundary I} → Diagram I a b → Prop
  | box (a b) : Glued ok (box a b)
  | wire (i : I) : Glued ok (identity (.wire i))
  | reframe {a b x y} (e : Move I x a) (t : Move I b y)
      {f : Diagram I a b} : Glued ok f → Glued ok (reframe e t f)
  | after {a b x} {k : Frame I} {f : Diagram I x (k.plug a)} {g : Diagram I a b} :
      ok a → Glued ok f → Glued ok g → Glued ok (after k f g)
  | before {a b x} {k : Frame I} {f : Diagram I a b} {g : Diagram I (k.plug b) x} :
      ok b → Glued ok f → Glued ok g → Glued ok (before k f g)
  | forward {a b x y z} {f : Diagram I a (x ⋆ᵇ y)} {g : Diagram I (y ⋆ᵇ z) b} :
      ok y → Glued ok f → Glued ok g → Glued ok (forward f g)
  | backward {a b x y z} {f : Diagram I a (y ⋆ᵇ z)} {g : Diagram I (x ⋆ᵇ y) b} :
      ok y → Glued ok f → Glued ok g → Glued ok (backward f g)

variable {a b : Boundary I}

def Connected (s : Diagram I a b) := Glued Positive s
def Tree (s : Diagram I a b) := Glued (fun x => ∃ i, x = wire i) s

theorem Glued.preserved [IsFrobeniusMonoidal F] {ok : Boundary I → Prop}
    (h : ∀ y, ok y → y.Cancels c F) {s : Diagram I a b} (t : Glued ok s) : s.Preserved c F := by
  unfold Preserved
  induction t with
  | box => intro; rfl
  | wire =>
    intro u
    simp only [value,conjugate,join,split,Functor.map_id,Category.id_comp]
    rfl
  | reframe e t _ ih =>
    intro u
    simp only [value,transport,ih,conjugate,Functor.map_comp,Category.assoc,
      Move.join_hom_assoc,Move.split_hom]
  | after m _ _ ih ik =>
    intro u
    simp only [value,transport,ih,ik]
    exact Frame.attach_after c F _ _ _ (h _ m)
  | before m _ _ ih ik =>
    intro u
    simp only [value,transport,ih,ik]
    exact Frame.attach_before c F _ _ _ (h _ m)
  | forward m _ _ ih ik =>
    intro u
    simp only [value,transport,ih,ik]
    exact forward_overlap c F _ _ (h _ m)
  | backward m _ _ ih ik =>
    intro u
    simp only [value,transport,ih,ik]
    exact backward_overlap c F _ _ (h _ m)

theorem Connected.preserved [IsSeparableFrobenius F] {s : Diagram I a b}
    (t : s.Connected) : s.Preserved c F :=
  Glued.preserved c F (fun _ q => Positive.cancels c F q) t

theorem Tree.preserved [IsFrobeniusMonoidal F] {s : Diagram I a b}
    (t : s.Tree) : s.Preserved c F :=
  Glued.preserved c F (ok := fun x => ∃ i, x = wire i) (by rintro _ ⟨i,rfl⟩; exact cancels_wire c F i) t

end Diagram
end CatLib.StringDiagram
