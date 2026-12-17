/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:57 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.TransportStrand

/-! # Naturality of the five whiskerings

The strict laws move individual changes of triangle 1-cells past
reassociation. The naturality of the interchanger handles the disjoint
contractions in the fifth vertex of the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}


namespace Strand
variable {X Y Z : B}
omit [Strict B] in
def preIso (a : Strand X Y) (Z : B) : precomp Z a.src ≅ precomp Z a.dst :=
  NatIso.ofComponents (fun f => whiskerRightIso a.iso f) (by
    intro f g h
    exact whisker_exchange a.iso.hom h)

omit [Strict B] in
def postIso (X : B) (a : Strand Y Z) : postcomp X a.src ≅ postcomp X a.dst :=
  NatIso.ofComponents (fun f => whiskerLeftIso f a.iso) (by
    intro f g h
    exact (whisker_exchange h a.iso.hom).symm)

omit [Strict B] in
theorem preSquare (a : Strand X Y) (b : Strand Y Z) :
    (Iso.refl _).hom ≫ (a ⋆ₛ b).iso.hom =
      (a.preIso Z).hom.app b.src ≫ (precomp Z a.dst).map b.iso.hom ≫ (Iso.refl _).hom := by
  rw [Iso.refl_hom,Category.id_comp,Iso.refl_hom,Category.comp_id]
  rfl

omit [Strict B] in
theorem turn (a : Strand X Y) (b : Strand Y Z) :
    (a ⋆ₛ b).iso.hom = a.src ◁ b.iso.hom ≫ a.iso.hom ▷ b.dst :=
  (whisker_exchange a.iso.hom b.iso.hom).symm

omit [Strict B] in
theorem postSquare (a : Strand X Y) (b : Strand Y Z) {c : Strand X Z} (e : a ⋆ₛ b = c) :
    eqToHom (congrArg Strand.src e) ≫ c.iso.hom =
      a.src ◁ b.iso.hom ≫ a.iso.hom ▷ b.dst ≫ eqToHom (congrArg Strand.dst e) := by
  rw [square e, turn, Category.assoc]

end Strand
open Strand

namespace Simplex.Change
variable {s : Simplex G} (d : Change s)

abbrev t012 := Strand.of d.i012
abbrev t013 := Strand.of d.i013
abbrev t014 := Strand.of d.i014
abbrev t023 := Strand.of d.i023
abbrev t024 := Strand.of d.i024
abbrev t034 := Strand.of d.i034
abbrev t123 := Strand.of d.i123
abbrev t124 := Strand.of d.i124
abbrev t134 := Strand.of d.i134
abbrev t234 := Strand.of d.i234

abbrev first := right G (right G d.t012 s.e23) s.e34
abbrev middle := right G (before (G.α s.e01 s.e12 s.e23) (left G s.e01 d.t123)) s.e34
abbrev last := before (G.α (G.obj s.e01 s.e12) s.e23 s.e34)
  (left G (G.obj s.e01 s.e12) d.t234)

abbrev start := d.first ⋆ₛ right G d.t023 s.e34 ⋆ₛ d.t034
abbrev second := d.middle ⋆ₛ right G d.t013 s.e34 ⋆ₛ d.t034
abbrev third := d.middle ⋆ₛ before (G.α s.e01 s.e13 s.e34) (left G s.e01 d.t134) ⋆ₛ d.t014
abbrev fourth := d.last ⋆ₛ before (G.α s.e01 s.e12 s.e24) (left G s.e01 d.t124) ⋆ₛ d.t014
abbrev fifth := d.first ⋆ₛ before (G.α s.e02 s.e23 s.e34) (left G s.e02 d.t234) ⋆ₛ d.t024

/-- The only non-strict crossing of disjoint triangle contractions
respects both triangle changes and the output change. -/
theorem exchange :
    Comm d.fifth (d.last ⋆ₛ right G d.t012 s.e24 ⋆ₛ d.t024)
      s.exchange d.target.exchange := by
  let p := G.α (G.obj s.e01 s.e12) s.e23 s.e34
  let A := d.first ⋆ₛ before (G.α s.e02 s.e23 s.e34) (left G s.e02 d.t234)
  let B := d.last ⋆ₛ right G d.t012 s.e24
  have u := (Strand.exchange G d.t012 d.t234).pre p
  have a : A = before p (right G d.t012 (G.obj s.e23 s.e34) ⋆ₛ left G s.e02 d.t234) := by
    unfold A first p
    rw [before_eq,before_eq,← Strand.assoc,rr,Strand.assoc]
  have b : B = before p (left G (G.obj s.e01 s.e12) d.t234 ⋆ₛ right G d.t012 s.e24) := by
    unfold B last p
    rw [before_eq,before_eq,Strand.assoc]
  have l : d.fifth = A ⋆ₛ d.t024 := (Strand.assoc ..).symm
  have r : d.last ⋆ₛ right G d.t012 s.e24 ⋆ₛ d.t024 = B ⋆ₛ d.t024 := (Strand.assoc ..).symm
  have v := (Comm.of_eq a (congrArg Strand.src a) (congrArg Strand.dst a)).trans
    (u.trans (Comm.of_eq b (congrArg Strand.src b) (congrArg Strand.dst b)).inv)
  exact (Comm.of_eq l (congrArg Strand.src l) (congrArg Strand.dst l)).trans
    ((v.post d.t024).trans (Comm.of_eq r (congrArg Strand.src r) (congrArg Strand.dst r)).inv)

theorem src0123 :
    right G (right G d.t012 s.e23 ⋆ₛ d.t023) s.e34 ⋆ₛ d.t034 = d.start := by
  rw [right_seq,Strand.assoc]

theorem tgt0123 :
    right G (before (G.α s.e01 s.e12 s.e23) (left G s.e01 d.t123) ⋆ₛ d.t013)
      s.e34 ⋆ₛ d.t034 = d.second := by
  rw [right_seq,Strand.assoc]

theorem src1234 :
    before s.shift (left G s.e01 (right G d.t123 s.e34 ⋆ₛ d.t134)) ⋆ₛ d.t014 = d.third := by
  unfold third middle
  rw [before_eq,before_eq,before_eq,right_seq,right_unit,left_seq]
  simp only [Strand.assoc]
  rw [← Strand.assoc (right G (left G s.e01 d.t123) s.e34),rl,Strand.assoc,
    ← Strand.assoc (unit (G.R (G.α s.e01 s.e12 s.e23) s.e34)),seq_unit]

theorem tgt1234 :
    before s.shift (left G s.e01
      (before (G.α s.e12 s.e23 s.e34) (left G s.e12 d.t234) ⋆ₛ d.t124)) ⋆ₛ d.t014 =
      d.fourth := by
  unfold fourth last
  simp only [before_eq,left_seq,left_unit,Strand.assoc]
  rw [← Strand.assoc (left G (G.obj s.e01 s.e12) d.t234),ll,Strand.assoc,
    ← Strand.assoc,← Strand.assoc (unit (G.α (G.obj s.e01 s.e12) s.e23 s.e34)),
    seq_unit,seq_unit]
  have p : s.shift ≫ G.L s.e01 (G.α s.e12 s.e23 s.e34) =
      G.α (G.obj s.e01 s.e12) s.e23 s.e34 ≫ G.α s.e01 s.e12 (G.obj s.e23 s.e34) := by
    simp only [Simplex.shift,MonoidStructure.α,G.R_eq,G.L_eq,eqToHom_trans]
  rw [p]


/-- Every choice of isomorphisms of the ten triangle labels induces
a coherent comparison of all five whiskering functors. -/
def lift : d.Lift where
  start := d.start.iso
  second := d.second.iso
  third := d.third.iso
  fourth := d.fourth.iso
  fifth := d.fifth.iso
  a0123 := {
    iso := Functor.isoWhiskerLeft ((rightTensor G s.e34).mapFunctor s.q0123.input s.e03)
      (postIso _ d.t034)
    src := postSquare _ _ d.src0123
    tgt := postSquare _ _ d.tgt0123 }
  a0134 := {
    iso := d.middle.preIso _
    src := preSquare d.middle (right G d.t013 s.e34 ⋆ₛ d.t034)
    tgt := preSquare d.middle (before (G.α s.e01 s.e13 s.e34) (left G s.e01 d.t134) ⋆ₛ d.t014) }
  a1234 := {
    iso := Functor.isoWhiskerLeft ((leftTensor G s.e01).mapFunctor s.q1234.input s.e14)
      (Functor.isoWhiskerLeft (precomp _ s.shift) (postIso _ d.t014))
    src := postSquare _ _ d.src1234
    tgt := postSquare _ _ d.tgt1234 }
  a0124 := {
    iso := d.last.preIso _
    src := by
      have h := d.exchange.inv
      unfold Comm at h
      rw [show (d.last ⋆ₛ right G d.t012 s.e24 ⋆ₛ d.t024).iso.hom =
        d.last.iso.hom ▷ s.q0124.left ≫ d.target.last ◁ d.q0124.left.hom from rfl,
        Category.assoc] at h
      exact h
    tgt := preSquare d.last (before (G.α s.e01 s.e12 s.e24) (left G s.e01 d.t124) ⋆ₛ d.t014) }
  a0234 := {
    iso := d.first.preIso _
    src := preSquare d.first (right G d.t023 s.e34 ⋆ₛ d.t034)
    tgt := preSquare d.first (before (G.α s.e02 s.e23 s.e34) (left G s.e02 d.t234) ⋆ₛ d.t024) }

end Simplex.Change
end CatLib.TwoCategory.StateSum.TenJ
