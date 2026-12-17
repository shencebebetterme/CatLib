/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:59:05 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Global

/-! # Changes of tetrahedral labels in the 10j symbol

Douglas–Reutter, §4.1.1, Lemma 4.1.4 (https://arxiv.org/abs/1812.11933).
The edge objects are fixed. Changes of tetrahedral boundary paths act by
conjugation on the two spaces of 2-cells. Naturality at the endpoints of
each whiskering arc makes the five comparisons cancel around the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

namespace Arc
variable {C D : Type*} [Category* C] [Category* D]
    {x y x' y' : C} {p q p' q' : D}

/-- A change of whiskering functor, with commuting squares at its two ends.
These squares involve only the identifications, before inserting a vector. -/
structure Comparison (a : Arc x y p q) (b : Arc x' y' p' q')
    (i : x ≅ x') (j : y ≅ y') (l : p ≅ p') (r : q ≅ q') where
  iso : a.F ≅ b.F
  src : a.src.hom ≫ l.hom = iso.hom.app x ≫ b.F.map i.hom ≫ b.src.hom
  tgt : a.tgt.hom ≫ r.hom = iso.hom.app y ≫ b.F.map j.hom ≫ b.tgt.hom

namespace Comparison
variable {a : Arc x y p q} {b : Arc x' y' p' q'}
    {i : x ≅ x'} {j : y ≅ y'} {l : p ≅ p'} {r : q ≅ q'}
    (d : Comparison a b i j l r)

def rev : Comparison a.rev b.rev j i r l := ⟨d.iso,d.tgt,d.src⟩

include d in
/-- Naturality on an arbitrary 2-cell, with no invertibility assumption on it. -/
@[reassoc] theorem map (z : x ⟶ y) :
    l.hom ≫ b.map (i.inv ≫ z ≫ j.hom) = a.map z ≫ r.hom := by
  apply (cancel_epi a.src.hom).mp
  rw [← Category.assoc,d.src]
  simp only [Arc.map,Category.assoc,Iso.hom_inv_id_assoc,Functor.map_comp,
    d.tgt]
  rw [← b.F.map_comp_assoc,i.hom_inv_id,b.F.map_id,Category.id_comp,
    d.iso.hom.naturality_assoc]

end Comparison
end Arc

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}

/-- An isomorphic choice of a triangle 1-cell. -/
structure Replacement {C : Type*} [Category* C] (f : C) where
  target : C
  iso : f ≅ target

namespace Tetra
variable (q : Tetra G)

/-- Replace each of the four triangle labels by an isomorphic one. -/
structure Change where
  i012 : Replacement q.t012
  i013 : Replacement q.t013
  i023 : Replacement q.t023
  i123 : Replacement q.t123

namespace Change
variable {q} (d : Change q)

def target : Tetra G :=
  {q with
    t012 := d.i012.target
    t013 := d.i013.target
    t023 := d.i023.target
    t123 := d.i123.target}

/-- Changes of the two composite paths induced by the triangle changes. -/
def left : q.left ≅ d.target.left :=
  whiskerRightIso (((rightTensor G q.e23).mapFunctor _ _).mapIso d.i012.iso) q.t023 ≪≫
    whiskerLeftIso _ d.i023.iso

def right : q.right ≅ d.target.right :=
  whiskerRightIso (whiskerLeftIso _
    (((leftTensor G q.e01).mapFunctor _ _).mapIso d.i123.iso)) q.t013 ≪≫
      whiskerLeftIso _ d.i013.iso

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

def pos (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] :
    q.Pos ≃ₗ[k] d.target.Pos := Linear.homCongr k d.left d.right

def neg (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] :
    q.Neg ≃ₗ[k] d.target.Neg := Linear.homCongr k d.right d.left

/-- The two boundary changes preserve the trace pairing, by cyclicity. -/
theorem pairing (T : CyclicTrace k (q.input ⟶ q.e03) k) (u : q.Pos) (v : q.Neg) :
    T.contraction d.target.left d.target.right (d.neg k v) (d.pos k u) =
      T.contraction q.left q.right v u :=
  T.contraction_congr d.left d.right u v

end Change
end Tetra

namespace Simplex
variable (s : Simplex G)

/-- Ten invertible 2-cells, one on every triangle, with no change to edge objects. -/
structure Change where
  i012 : Replacement s.t012
  i013 : Replacement s.t013
  i014 : Replacement s.t014
  i023 : Replacement s.t023
  i024 : Replacement s.t024
  i034 : Replacement s.t034
  i123 : Replacement s.t123
  i124 : Replacement s.t124
  i134 : Replacement s.t134
  i234 : Replacement s.t234

namespace Change
variable {s} (d : Change s)

def target : Simplex G :=
  {s with
    t012 := d.i012.target
    t013 := d.i013.target
    t014 := d.i014.target
    t023 := d.i023.target
    t024 := d.i024.target
    t034 := d.i034.target
    t123 := d.i123.target
    t124 := d.i124.target
    t134 := d.i134.target
    t234 := d.i234.target}

abbrev q0123 : s.q0123.Change :=
  ⟨d.i012, d.i013, d.i023, d.i123⟩

abbrev q0134 : s.q0134.Change :=
  ⟨d.i013, d.i014, d.i034, d.i134⟩

abbrev q1234 : s.q1234.Change :=
  ⟨d.i123, d.i124, d.i134, d.i234⟩

abbrev q0124 : s.q0124.Change :=
  ⟨d.i012, d.i014, d.i024, d.i124⟩

abbrev q0234 : s.q0234.Change :=
  ⟨d.i023, d.i024, d.i034, d.i234⟩

/-- Coherent whiskerings on all five sides. The conditions are squares
at the ten arc endpoints and involve no associator vectors or traces. -/
structure Lift where
  start : s.start ≅ d.target.start
  second : s.second ≅ d.target.second
  third : s.third ≅ d.target.third
  fourth : s.fourth ≅ d.target.fourth
  fifth : s.fifth ≅ d.target.fifth
  a0123 : Arc.Comparison s.a0123 d.target.a0123 d.q0123.left d.q0123.right start second
  a0134 : Arc.Comparison s.a0134 d.target.a0134 d.q0134.left d.q0134.right second third
  a1234 : Arc.Comparison s.a1234 d.target.a1234 d.q1234.left d.q1234.right third fourth
  a0124 : Arc.Comparison s.a0124 d.target.a0124 d.q0124.left d.q0124.right fifth fourth
  a0234 : Arc.Comparison s.a0234 d.target.a0234 d.q0234.left d.q0234.right start fifth

namespace Lift
variable {d : Change s} (e : Lift d)
variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]
variable (k)

theorem positive (a : s.q0123.Pos) (b : s.q0134.Pos) (c : s.q1234.Pos)
    (x : s.q0124.Neg) (y : s.q0234.Neg) :
    e.start.hom ≫ d.target.positive
      (d.q0123.pos k a) (d.q0134.pos k b) (d.q1234.pos k c)
      (d.q0124.neg k x) (d.q0234.neg k y) =
      s.positive a b c x y ≫ e.start.hom := by
  simp only [Simplex.positive,Tetra.Change.pos,Tetra.Change.neg,Linear.homCongr_apply, Category.assoc]
  rw [e.a0123.map_assoc]
  rw [e.a0134.map_assoc]
  rw [e.a1234.map_assoc]
  rw [e.a0124.rev.map_assoc]
  rw [e.a0234.rev.map]


theorem negative (y : s.q0234.Pos) (x : s.q0124.Pos) (c : s.q1234.Neg)
    (b : s.q0134.Neg) (a : s.q0123.Neg) :
    e.start.hom ≫ d.target.negative
      (d.q0234.pos k y) (d.q0124.pos k x) (d.q1234.neg k c)
      (d.q0134.neg k b) (d.q0123.neg k a) =
      s.negative y x c b a ≫ e.start.hom := by
  simp only [Simplex.negative,Tetra.Change.pos,Tetra.Change.neg,Linear.homCongr_apply, Category.assoc]
  rw [e.a0234.map_assoc]
  rw [e.a0124.map_assoc]
  rw [e.a1234.rev.map_assoc]
  rw [e.a0134.rev.map_assoc]
  rw [e.a0123.rev.map]


end Lift

end Change
end Simplex
end CatLib.TwoCategory.StateSum.TenJ
