/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.EqToHom

@[expose] public section
universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

structure PlanarPivotal where
  dual {a b : B} : (a ⟶ b) → (b ⟶ a)
  adj {a b : B} (f : a ⟶ b) : f ⊣ dual f
  dual_id (a : B) : dual (𝟙 a) = 𝟙 a
  dual_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : dual (f ≫ g) = dual g ≫ dual f
  unit_id (a : B) :
    (adj (𝟙 a)).unit ≫ eqToHom (congrArg (𝟙 a ≫ ·) (dual_id a)) = (Adjunction.id a).unit
  counit_id (a : B) :
    eqToHom (congrArg (· ≫ 𝟙 a) (dual_id a)).symm ≫ (adj (𝟙 a)).counit =
      (Adjunction.id a).counit
  unit_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (adj (f ≫ g)).unit ≫ eqToHom (congrArg ((f ≫ g) ≫ ·) (dual_comp f g)) =
      ((adj f).comp (adj g)).unit
  counit_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    eqToHom (congrArg (· ≫ (f ≫ g)) (dual_comp f g)).symm ≫ (adj (f ≫ g)).counit =
      ((adj f).comp (adj g)).counit
  dual_dual {a b : B} (f : a ⟶ b) : dual (dual f) = f
  mate_eq {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    conjugateEquiv (adj g) (adj f) α = (conjugateEquiv (adj (dual f)) (adj (dual g))).symm
      (eqToHom (dual_dual f) ≫ α ≫ eqToHom (dual_dual g).symm)

variable {B}

namespace PlanarPivotal

variable (P : PlanarPivotal B) {a b : B} {f : a ⟶ b}

/-- The chosen units of equal 1-morphisms. -/
theorem adj_unit_congr {a b : B} {q q' : a ⟶ b} (h : q = q') :
    (P.adj q).unit = (P.adj q').unit ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The chosen counits of equal 1-morphisms. -/
theorem adj_counit_congr {a b : B} {q q' : a ⟶ b} (h : q = q') :
    (P.adj q).counit = eqToHom (by rw [h]) ≫ (P.adj q').counit := by
  subst h
  simp

def leftTrace (α : f ⟶ f) : 𝟙 a ⟶ 𝟙 a :=
  (P.adj f).unit ≫ α ▷ P.dual f ≫ eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f).symm) ≫
    (P.adj (P.dual f)).counit

def rightTrace (α : f ⟶ f) : 𝟙 b ⟶ 𝟙 b :=
  (P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f)) ≫
    P.dual f ◁ α ≫ (P.adj f).counit

end PlanarPivotal

end CategoryTheory.Bicategory
