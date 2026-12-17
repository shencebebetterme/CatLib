/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:55:25 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Basic

/-! # The canonical algebra structure of the tensor unit

The canonical multiplication is the 1-cell given by `I ⊗ I = I`.
Every object `X` has the action `I ⊗ X ⟶ X` given by the left unit law.
The proof checks the interchanger in the pentagon by cubicality.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory Pasting
variable {B : Type*} [Bicategory B] [Strict B]

namespace IsIdentity
variable {C : Type*} [Category* C] {U V : C} {X Y Z : B}

/-- Two 2-cells induced by equalities between the same endpoints agree. -/
theorem unique {e f : U ≅ V} (h : IsIdentity e) (k : IsIdentity f) : e = f := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  rfl

theorem transport (h : U = V) : IsIdentity (eqToIso h) := ⟨h, rfl⟩

theorem symm {e : U ≅ V} (h : IsIdentity e) : IsIdentity e.symm := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p.symm, rfl⟩

omit [Strict B] in
theorem left (b : X ⟶ Y) {s t : Y ⟶ Z} {e : s ≅ t} (h : IsIdentity e) :
    IsIdentity (whiskerLeftIso b e) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, Iso.ext (whiskerLeft_id _ _)⟩

omit [Strict B] in
theorem right {s t : X ⟶ Y} {e : s ≅ t} (b : Y ⟶ Z) (h : IsIdentity e) :
    IsIdentity (whiskerRightIso e b) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, Iso.ext (id_whiskerRight _ _)⟩

omit [Strict B] in
theorem precompose {b : X ⟶ Y} {s t : Y ⟶ Z} {e : s ≅ t} {u v : X ⟶ Z}
    {p : u = b ≫ s} {q : v = b ≫ t} (h : IsIdentity e) : IsIdentity (pre b e p q) :=
  (transport p).trans ((h.left b).trans (transport q.symm))

omit [Strict B] in
theorem postcompose {s t : X ⟶ Y} {e : s ≅ t} {b : Y ⟶ Z} {u v : X ⟶ Z}
    {p : u = s ≫ b} {q : v = t ≫ b} (h : IsIdentity e) : IsIdentity (post e b p q) :=
  (transport p).trans ((h.right b).trans (transport q.symm))

/-- The interchanger of identity transports is itself a transport. -/
theorem interchange (G : MonoidStructure B) {W : B} (p : X = Y) (q : Z = W) :
    IsIdentity (G.interchanger (eqToHom p) (eqToHom q)) := by
  subst Y W
  unfold MonoidStructure.interchanger
  exact (G.cubical.fst (𝟙 Z) (𝟙 X) (𝟙 Z)).symm.trans
    ((transport _).trans (G.cubical.fst (𝟙 Z) (𝟙 X) (𝟙 Z)))

/-- When the local constraints are identity transports, the long and
short paths in the pentagon coincide by cubicality. -/
theorem pentagon {G : MonoidStructure B} {A X : B} {p : G.obj A A = A} {q : G.obj A X = X}
    {a : Assoc G (eqToHom p) (eqToHom p)} {b : Assoc G (eqToHom p) (eqToHom q)}
    (ha : IsIdentity a) (hb : IsIdentity b) :
    pentagonLong G (eqToHom p) (eqToHom q) a b = pentagonShort G (eqToHom p) (eqToHom q) b := by
  apply unique
  · exact ((transport _).trans ((ha.map (G.tensoringRight X).toPseudofunctor).trans
      (transport _))).postcompose.trans ((hb.left _).trans
        (hb.map (G.tensoringLeft A).toPseudofunctor).precompose.postcompose)
  · exact (hb.left _).trans ((interchange G p q).precompose.postcompose.trans (hb.left _))

/-- The analogous assertion for the two paths removing the unit. -/
theorem triangle {G : MonoidStructure B} {A X : B} {m : G.obj A A ⟶ A} {i : G.unit ⟶ A}
    {r : G.obj A X ⟶ X} {ρ : Right G m i} {b : Assoc G m r} {l : Left G i r}
    (hρ : IsIdentity ρ) (hb : IsIdentity b) (hl : IsIdentity l) :
    triangleRight G m i r ρ = triangleLeft G m i r b l :=
  unique (hρ.map (G.tensoringRight X).toPseudofunctor).postcompose
    ((hb.left _).trans (hl.map (G.tensoringLeft A).toPseudofunctor).postcompose)

end IsIdentity

namespace Algebra
variable (G : MonoidStructure B)

/-- The strict unit action has an identity associator. -/
theorem unit_assoc (X : B) :
    first G (eqToHom (G.left_obj G.unit)) X ≫ eqToHom (G.left_obj X) =
      last G (eqToHom (G.left_obj X)) ≫ eqToHom (G.left_obj X) := by
  simp only [first, last, MonoidStructure.α, G.R_eq, G.L_eq, eqToHom_trans]

/-- Acting by the unit of the unit algebra is the identity. -/
theorem unit_left (X : B) :
    insertL G (𝟙 G.unit) X ≫ eqToHom (G.left_obj X) = 𝟙 X := by
  simp [insertL, MonoidStructure.R]

/-- The canonical pseudomonoid on `I`, with multiplication `I ⊗ I ⟶ I`. -/
def unit : Algebra G G.unit where
  mul := eqToHom (G.left_obj G.unit)
  one := 𝟙 G.unit
  assoc := eqToIso (unit_assoc G G.unit)
  left := eqToIso (unit_left G G.unit)
  right := eqToIso (by simp [insertR, MonoidStructure.L])
  pentagon := IsIdentity.pentagon (.transport _) (.transport _)
  triangle := IsIdentity.triangle (.transport _) (.transport _) (.transport _)

/-- Every object carries the unit action, with `I ⊗ X ⟶ X` the
1-cell induced by the left unit equation of the Gray monoid. -/
def unitModule (X : B) : (unit G).LeftModule X where
  act := eqToHom (G.left_obj X)
  assoc := eqToIso (unit_assoc G X)
  left := eqToIso (unit_left G X)
  pentagon := IsIdentity.pentagon (.transport _) (.transport _)
  triangle := IsIdentity.triangle (.transport _) (.transport _) (.transport _)

end Algebra
end CatLib.TwoCategory.Gray
