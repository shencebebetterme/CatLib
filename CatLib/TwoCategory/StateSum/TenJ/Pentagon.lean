/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:33 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Arc

/-! # The two oriented pentagonator endomorphisms

Follow the boundary orientations in Douglas–Reutter, Definition 3.3.8.
The long side is traversed first for the positive orientation. There
is no assumption that the five 2-cells are invertible. If they are,
reversing the orientation and inverting all the inputs inverts the
entire endomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Simplex
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G)

/-- Positive boundary, in face order `0123 0134 1234 0124 0234`. -/
def positive (a : s.q0123.Pos) (b : s.q0134.Pos) (c : s.q1234.Pos)
    (d : s.q0124.Neg) (e : s.q0234.Neg) : s.start ⟶ s.start :=
  s.a0123.map a ≫ s.a0134.map b ≫ s.a1234.map c ≫ s.a0124.rev.map d ≫ s.a0234.rev.map e

/-- Negative boundary, in face order `0234 0124 1234 0134 0123`. -/
def negative (e : s.q0234.Pos) (d : s.q0124.Pos) (c : s.q1234.Neg)
    (b : s.q0134.Neg) (a : s.q0123.Neg) : s.start ⟶ s.start :=
  s.a0234.map e ≫ s.a0124.map d ≫ s.a1234.rev.map c ≫ s.a0134.rev.map b ≫ s.a0123.rev.map a

variable (a : s.q0123.left ≅ s.q0123.right) (b : s.q0134.left ≅ s.q0134.right)
    (c : s.q1234.left ≅ s.q1234.right) (d : s.q0124.left ≅ s.q0124.right)
    (e : s.q0234.left ≅ s.q0234.right)

/-- The long side with three associators, going from `start` to `fourth`. -/
def long : s.start ≅ s.fourth :=
  s.a0123.mapIso a ≪≫ s.a0134.mapIso b ≪≫ s.a1234.mapIso c

/-- The short side with two associators and the interchanger. -/
def short : s.start ≅ s.fourth := s.a0234.mapIso e ≪≫ s.a0124.mapIso d

/-- Both orientations as a single isomorphism when all inputs are invertible. -/
def circuit : s.start ≅ s.start where
  hom := s.positive a.hom b.hom c.hom d.inv e.inv
  inv := s.negative e.hom d.hom c.inv b.inv a.inv
  hom_inv_id := by
    let f := s.a0123.mapIso a
    let g := s.a0134.mapIso b
    let h := s.a1234.mapIso c
    let i := s.a0124.mapIso d
    let j := s.a0234.mapIso e
    change (f.hom ≫ g.hom ≫ h.hom ≫ i.inv ≫ j.inv) ≫ j.hom ≫ i.hom ≫ h.inv ≫ g.inv ≫ f.inv = _
    simp
  inv_hom_id := by
    let f := s.a0123.mapIso a
    let g := s.a0134.mapIso b
    let h := s.a1234.mapIso c
    let i := s.a0124.mapIso d
    let j := s.a0234.mapIso e
    change (j.hom ≫ i.hom ≫ h.inv ≫ g.inv ≫ f.inv) ≫ f.hom ≫ g.hom ≫ h.hom ≫ i.inv ≫ j.inv = _
    simp

theorem circuit_factor : s.circuit a b c d e = s.long a b c ≪≫ (s.short d e).symm := by
  apply Iso.ext
  change _ = ((s.a0123.map a.hom ≫ s.a0134.map b.hom ≫ s.a1234.map c.hom) ≫
    s.a0124.rev.map d.inv ≫ s.a0234.rev.map e.inv)
  simp only [circuit, positive, Category.assoc]

/-- The pentagon compares the two sides exactly when there is no
residual automorphism around the oriented boundary. -/
theorem circuit_eq_refl_iff :
    s.circuit a b c d e = Iso.refl _ ↔ s.long a b c = s.short d e := by
  rw [circuit_factor]
  constructor
  · intro h
    have := congrArg (· ≪≫ s.short d e) h
    simpa using this
  · intro h
    simp [h]

end CatLib.TwoCategory.StateSum.TenJ.Simplex
