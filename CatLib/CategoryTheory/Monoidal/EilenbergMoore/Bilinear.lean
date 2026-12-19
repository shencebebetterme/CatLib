/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:43:17 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra
public import CatLib.CategoryTheory.Monoidal.KleisliTensor

/-! # Bilinear maps for a monoidal monad -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {A B D E H : T.Algebra} {X Y : C}

/-- A map of two variables, compatible with the actions simultaneously. -/
def Bilin (A B D : T.Algebra) (f : A.A ⊗ B.A ⟶ D.A) : Prop :=
  (A.a ⊗ₘ B.a) ≫ f = μ T.toFunctor A.A B.A ≫ T.map f ≫ D.a

theorem Bilin.pre {f : A.A ⊗ B.A ⟶ D.A} (h : Bilin A B D f) (u : E ⟶ A) (v : H ⟶ B) :
    Bilin E H D ((u.f ⊗ₘ v.f) ≫ f) := by
  unfold Bilin
  rw [tensorHom_comp_tensorHom_assoc,← u.h,← v.h,← tensorHom_comp_tensorHom,assoc,h,
    μ_natural_assoc,T.map_comp,assoc]

theorem Bilin.post {f : A.A ⊗ B.A ⟶ D.A} (h : Bilin A B D f) (u : D ⟶ E) :
    Bilin A B E (f ≫ u.f) := by
  unfold Bilin
  rw [← assoc,h,assoc,assoc,T.map_comp,assoc,u.h]

section
omit [MonoidalCategory C] [IsMonoidalMonad T]
def extend (D : T.Algebra) (f : X ⟶ D.A) : T.free.obj X ⟶ D :=
  ⟨T.map f ≫ D.a, by
    change T.map _ ≫ D.a = T.μ.app _ ≫ _
    erw [T.map_comp,assoc,← D.assoc,T.μ.naturality_assoc f]⟩

@[reassoc] theorem gen (D : T.Algebra) (f : X ⟶ D.A) :
    T.η.app X ≫ (extend D f).f = f := by
  change T.η.app X ≫ T.map f ≫ D.a = _
  erw [← T.η.naturality_assoc,D.unit,comp_id]
  rfl

theorem free_ext {f g : T.free.obj X ⟶ D} (h : T.η.app X ≫ f.f = T.η.app X ≫ g.f) :
    f = g := by
  apply Monad.Algebra.Hom.ext
  have e := congrArg (fun v => T.map v ≫ D.a) h
  rw [T.map_comp,assoc,f.h,T.map_comp,assoc,g.h] at e
  change T.map _ ≫ T.μ.app X ≫ f.f = T.map _ ≫ T.μ.app X ≫ g.f at e
  erw [T.right_unit_assoc,T.right_unit_assoc] at e
  exact e

@[reassoc] theorem gen_free (f : X ⟶ Y) :
    T.η.app X ≫ (T.free.map f).f = f ≫ T.η.app Y := (T.η.naturality f).symm

end

theorem free_bilin (T : Monad C) [IsMonoidalMonad T] (X Y : C) :
    Bilin (T.free.obj X) (T.free.obj Y) (T.free.obj (X ⊗ Y)) (μ T.toFunctor X Y) :=
  (IsMonoidalMonad.mul_tensor X Y).symm

theorem Bilin.free_eq {f : T.obj X ⊗ T.obj Y ⟶ D.A}
    (h : Bilin (T.free.obj X) (T.free.obj Y) D f) :
    f = μ T.toFunctor X Y ≫ T.map ((T.η.app X ⊗ₘ T.η.app Y) ≫ f) ≫ D.a := by
  erw [T.map_comp,assoc,← μ_natural_assoc,← h,tensorHom_comp_tensorHom_assoc]
  change f = ((T.map _ ≫ T.μ.app X) ⊗ₘ (T.map _ ≫ T.μ.app Y)) ≫ _
  erw [T.right_unit,T.right_unit,id_tensorHom_id,id_comp]

theorem Bilin.free_ext {f g : T.obj X ⊗ T.obj Y ⟶ D.A}
    (h : Bilin (T.free.obj X) (T.free.obj Y) D f)
    (k : Bilin (T.free.obj X) (T.free.obj Y) D g)
    (e : (T.η.app X ⊗ₘ T.η.app Y) ≫ f = (T.η.app X ⊗ₘ T.η.app Y) ≫ g) :
    f = g := by
  rw [h.free_eq,e,← k.free_eq]

end CatLib.MonoidalEM
