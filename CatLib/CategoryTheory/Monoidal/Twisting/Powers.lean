/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:37:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SaavedraUnit
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Whiskering

/-! # Low tensor powers and their automorphisms without unit constraints

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §§3–4.
All powers associate to the left. Products of automorphisms are written in
Mathlib order, so the right factor acts first.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable (A : TensorReassociation C) (B : TensorReassociation D) (F : C ⥤ D)

/-- Apply a tensor bifunctor to a pair of independent variables. -/
def pair : C × C ⥤ C where
  obj X := A.tensor X.1 X.2
  map f := A.map f.1 f.2
  map_id _ := A.map_id _ _
  map_comp f g := (A.map_comp f.1 f.2 g.1 g.2).symm

/-- The second power of `F`. -/
abbrev two := F.prod F ⋙ pair B

/-- The third power of `F`. -/
abbrev three := (two B F).prod F ⋙ pair B

/-- The fourth power of `F`. -/
abbrev four := (three B F).prod F ⋙ pair B

/-- Apply an automorphism at a new tuple of arguments and transport the result. -/
def pull {F : C ⥤ D} {K : E ⥤ D} (T : E ⥤ C) (e : K ≅ T ⋙ F) :
    Aut F →* Aut K :=
  (Aut.autMulEquivOfIso e.symm).toMonoidHom.comp
    (((CategoryTheory.Functor.whiskeringLeft _ _ _).obj T).mapAut F)

theorem pull_hom {F : C ⥤ D} {K : E ⥤ D} (T : E ⥤ C) (e : K ≅ T ⋙ F)
    (a : Aut F) (X : E) :
    (pull T e a).asIso.hom.app X = e.hom.app X ≫ a.asIso.hom.app (T.obj X) ≫ e.inv.app X := rfl

/-- Insert a variable and leave it unchanged. -/
def addLeft (H : E ⥤ D) : Aut F →* Aut (H.prod F ⋙ pair B) where
  toFun a := .of (CategoryTheory.Functor.isoWhiskerRight
    (NatIso.prod (Iso.refl H) a.asIso) (pair B))
  map_one' := Aut.ext (Iso.ext (NatTrans.ext (funext fun _ => B.map_id _ _)))
  map_mul' a b := Aut.ext (Iso.ext (NatTrans.ext (funext fun X =>
    B.left_comp (H.obj X.1) (b.asIso.hom.app X.2) (a.asIso.hom.app X.2))))

/-- Append a variable and leave it unchanged. -/
def addRight (H : E ⥤ D) : Aut F →* Aut (F.prod H ⋙ pair B) where
  toFun a := .of (CategoryTheory.Functor.isoWhiskerRight
    (NatIso.prod a.asIso (Iso.refl H)) (pair B))
  map_one' := Aut.ext (Iso.ext (NatTrans.ext (funext fun _ => B.map_id _ _)))
  map_mul' a b := Aut.ext (Iso.ext (NatTrans.ext (funext fun X =>
    B.right_comp (b.asIso.hom.app X.1) (a.asIso.hom.app X.1) (H.obj X.2))))

variable {F} {H : C ⥤ D}

theorem aut_ext {a b : Aut F} (h : ∀ X, a.asIso.hom.app X = b.asIso.hom.app X) : a = b :=
  Aut.ext (Iso.ext (NatTrans.ext (funext h)))

theorem aut_eq_iff (a b : Aut F) :
    a = b ↔ ∀ X, a.asIso.hom.app X = b.asIso.hom.app X :=
  ⟨by rintro rfl _; rfl, aut_ext⟩

/-- The quotient of two candidates for the same constraint. -/
def diff (p q : F ≅ H) : Aut F := .of (p ≪≫ q.symm)

@[simp] theorem diff_self (p : F ≅ H) : diff p p = 1 := by
  apply Aut.ext
  exact Iso.self_symm_id p

theorem diff_mul (p q r : F ≅ H) : diff q r * diff p q = diff p r := by
  apply Aut.ext
  change (p ≪≫ q.symm) ≪≫ q ≪≫ r.symm = p ≪≫ r.symm
  simp

/-- Coordinates for all constraints, prior to imposing the monoidal axiom. -/
def coordinates (p : F ≅ H) : (F ≅ H) ≃ Aut F where
  toFun := diff p
  invFun a := a.asIso.symm ≪≫ p
  left_inv q := by simp [diff]
  right_inv a := by apply Aut.ext; simp [diff]

end CatLib.Twisting
