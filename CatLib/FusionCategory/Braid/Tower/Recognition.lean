/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:05:08 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.BlockUnit

/-! # Braided recognition on a generating block -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X σ} {t : Skein p X' σ}
open Skein
open TensorLink
variable {n : ℕ}
variable {A B H I : C} {A' B' H' I' : D}
variable {Z' : D}
open BraidedCategory
namespace Strands
variable (l : s.Spans) (r : t.Spans)

theorem four_cross (s : Skein p X σ) (t : Skein p X' σ) : (four s.system t.system).Cross (four s.system t.system) :=
  Cross.double (Cross.double (single_cross s t))

include l r in
theorem blocks (a : Strands s.system t.system A A') (cross : a.Cross a)
    {u : Retract (𝟙_ C) A} {v : Retract (𝟙_ D) A'}
    (h : Matched s.system t.system a.point a.point (u.r ≫ u.i) (v.r ≫ v.i)) :
    Nonempty (Blocks ℂ A A') := by
  let P := a.point
  let Q := a.act P
  let H := a.act Q
  refine ⟨{
    one := P.transfer l r
    two := Q.transfer l r
    three := H.transfer l r
    id := H.transfer_id l r
    comp := H.transfer_comp l r
    up := fun f => (Q.graph l r).mpr (a.right ((P.graph l r).mp rfl))
    up₂ := fun f => (H.graph l r).mpr (a.right ((Q.graph l r).mp rfl))
    unit := u
    unit' := v
    projection := (P.graph l r).mpr h
    beta := (Q.graph l r).mpr (Cross.point cross)
    shift := (H.graph l r).mpr (Cross.shift cross)
  }⟩

include l r in
/-- Turn a single matched unit projector into an equivalence once both
blocks contain every simple. -/

theorem recognize_on (a : Strands s.system t.system A A') (cross : a.Cross a)
    {u : Retract (𝟙_ C) A} {v : Retract (𝟙_ D) A'}
    (h : Matched s.system t.system a.point a.point (u.r ≫ u.i) (v.r ≫ v.i))
    (ca : Covers (tower X a.point.length)) (cb : Covers (tower X' a.point.length)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided ∧
      Nonempty (F.functor.obj (tower X a.point.length) ≅ tower X' a.point.length) := by
  obtain ⟨S⟩ := blocks l r a cross h
  obtain ⟨F,u,v,⟨i⟩⟩ := S.braided_on (fun k => ⟨(ca k).some.trans a.point.left.retract⟩)
    (fun k => ⟨(cb k).some.trans a.point.right.retract⟩)
  exact ⟨F,u,v,⟨F.functor.mapIso a.point.left ≪≫ i ≪≫ a.point.right.symm⟩⟩

include l r in
theorem recognize (a : Strands s.system t.system A A') (cross : a.Cross a)
    {u : Retract (𝟙_ C) A} {v : Retract (𝟙_ D) A'}
    (h : Matched s.system t.system a.point a.point (u.r ≫ u.i) (v.r ≫ v.i))
    (ca : Covers (tower X a.point.length)) (cb : Covers (tower X' a.point.length)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided := by
  obtain ⟨F,u,v,_⟩ := recognize_on l r a cross (u:=u) (v:=v) h ca cb
  exact ⟨F,u,v⟩

end Strands

open Strands

/-- The same cubic relation determines a braided fusion category when
the crossings and projections span the tower, and the fourth power
contains every simple. No equivalence of the underlying categories is assumed. -/
theorem recognition {s : Skein p X} {t : Skein p X'} (l : s.Spans) (r : t.Spans)
    (a : Covers (tower X 4)) (b : Covers (tower X' 4)) :
    ∃ F : C ≌ D, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided := by
  exact recognize l r (four s.system t.system) (four_cross s t)
    (u:=unitPair s.unit) (v:=unitPair t.unit) (unit_four s.system t.system) a b

end CatLib.BraidTower
