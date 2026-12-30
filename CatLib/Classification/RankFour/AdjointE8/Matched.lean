/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:15:53 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Global
public import CatLib.Classification.RankFour.AdjointE8.Splitting
public import CatLib.CategoryTheory.Monoidal.TensorRightLink

/-! # All elementary inclusions intertwine the two tensor links -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {F : C ⥤ D} {A Y : C} {B V : D}

namespace Splitting

structure Matched (S : Splitting A Y) (T : Splitting B V) (p : TensorLink F A B)
    (q : TensorLink F Y V) : Prop where
  cup : (TensorLink.unit F).Pairs (p.mul p) S.fib.cup T.fib.cup
  fork : p.Pairs (p.mul p) S.fib.tr T.fib.tr
  pass : (p.mul q).Pairs (q.mul p) S.pass.hom T.pass.hom
  vacuum : (TensorLink.unit F).Pairs (q.mul q) S.vacuum.i T.vacuum.i
  single : q.Pairs (q.mul q) S.single.i T.single.i
  mixed : (p.mul q).Pairs (q.mul q) S.mixed.i T.mixed.i

open TensorRightComparison

theorem matched (S : Splitting A Y) (T : Splitting B V)
    (p : F ⋙ tensorRight B ≅ tensorRight A ⋙ F)
    (q : F ⋙ tensorRight V ≅ tensorRight Y ⋙ F)
    (h : ∀ Z, S.diagram.AllAt T.diagram p q Z) :
    S.Matched T (TensorLink.ofNatIso p) (TensorLink.ofNatIso q) := by
  constructor
  · have u := pairs (unit C) (unit D) (prod (atom A) (atom A)) (prod (atom B) (atom B))
      (ActionComparison.one F) (ActionComparison.mul p p) S.fib.cup T.fib.cup (fun Z => (h Z).cup)
    rw [link_unit,link_prod] at u
    exact u
  · have u := pairs (atom A) (atom B) (prod (atom A) (atom A)) (prod (atom B) (atom B))
      p (ActionComparison.mul p p) S.fib.tr T.fib.tr (fun Z => (h Z).fork)
    rw [link_atom,link_prod] at u
    exact u
  · have u := pairs (prod (atom A) (atom Y)) (prod (atom B) (atom V)) (prod (atom Y) (atom A)) (prod (atom V) (atom B))
      (ActionComparison.mul p q) (ActionComparison.mul q p) S.pass.hom T.pass.hom (fun Z => (h Z).pass)
    rw [link_prod,link_prod] at u
    exact u
  · have u := pairs (unit C) (unit D) (prod (atom Y) (atom Y)) (prod (atom V) (atom V))
      (ActionComparison.one F) (ActionComparison.mul q q) S.vacuum.i T.vacuum.i (fun Z => (h Z).unit)
    rw [link_unit,link_prod] at u
    exact u
  · have u := pairs (atom Y) (atom V) (prod (atom Y) (atom Y)) (prod (atom V) (atom V))
      q (ActionComparison.mul q q) S.single.i T.single.i (fun Z => (h Z).single)
    rw [link_atom,link_prod] at u
    exact u
  · have u := pairs (prod (atom A) (atom Y)) (prod (atom B) (atom V)) (prod (atom Y) (atom Y)) (prod (atom V) (atom V))
      (ActionComparison.mul p q) (ActionComparison.mul q q) S.mixed.i T.mixed.i (fun Z => (h Z).mixed)
    rw [link_prod,link_prod] at u
    exact u

end Splitting

end CatLib.RankFour.AdjointE8
