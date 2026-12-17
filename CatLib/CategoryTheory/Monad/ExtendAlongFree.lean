/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:15:56 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Coequalizer

/-! # Extending a functor with a right monad action along the free-algebra functor

For a right action of a monad T on F : C ⥤ D, a T-algebra (X,a) is sent to
the coequalizer of F(a) and the action on F(X). On a free algebra this
coequalizer is F(X) itself.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] (T : Monad C) (F : C ⥤ D)

/-- A functor carrying a right action by precomposition with a monad. -/
structure FunctorMonadAction where
  /-- The action map `F(T X) → F X`, natural in X. -/
  act : T.toFunctor ⋙ F ⟶ F
  unit (X : C) : F.map (T.η.app X) ≫ act.app X = 𝟙 _
  assoc (X : C) : F.map (T.μ.app X) ≫ act.app X = act.app (T.obj X) ≫ act.app X

namespace FunctorMonadAction
variable {T F} (s : FunctorMonadAction T F) [HasCoequalizers D]

/-- The quotient of F(X) by the two actions of T. -/
def obj (M : T.Algebra) : D := coequalizer (F.map M.a) (s.act.app M.A)

/-- The universal quotient map. -/
def quotient (M : T.Algebra) : F.obj M.A ⟶ s.obj M := coequalizer.π _ _

instance (M : T.Algebra) : Epi (s.quotient M) := coequalizer.π_epi ..

@[reassoc] theorem balance (M : T.Algebra) :
    F.map M.a ≫ s.quotient M = s.act.app M.A ≫ s.quotient M := coequalizer.condition ..

/-- Morphisms of algebras act on the quotient by their underlying maps. -/
def map {M N : T.Algebra} (f : M ⟶ N) : s.obj M ⟶ s.obj N :=
  coequalizer.desc (F.map f.f ≫ s.quotient N) (by
    rw [← Category.assoc, ← F.map_comp, ← f.h, F.map_comp, Category.assoc, s.balance]
    exact (s.act.naturality_assoc f.f (s.quotient N)))

@[reassoc] theorem quotient_map {M N : T.Algebra} (f : M ⟶ N) :
    s.quotient M ≫ s.map f = F.map f.f ≫ s.quotient N := coequalizer.π_desc ..

/-- The extension of F to the category of all algebras over T. -/
def extension : T.Algebra ⥤ D where
  obj := s.obj
  map := s.map
  map_id M := by apply (cancel_epi (s.quotient M)).mp; simp [quotient_map]
  map_comp f g := by apply (cancel_epi (s.quotient _)).mp; simp [quotient_map, quotient_map_assoc]

/-- The action descends to an isomorphism from the extension at the free algebra to F(X). -/
def freeIso (X : C) : s.obj (T.free.obj X) ≅ F.obj X where
  hom := coequalizer.desc (s.act.app X) (s.assoc X)
  inv := F.map (T.η.app X) ≫ s.quotient (T.free.obj X)
  inv_hom_id := by
    rw [Category.assoc, show s.quotient (T.free.obj X) ≫ coequalizer.desc _ _ = s.act.app X from
      coequalizer.π_desc .., s.unit]
    rfl
  hom_inv_id := by
    apply (cancel_epi (s.quotient (T.free.obj X))).mp
    rw [show s.quotient (T.free.obj X) ≫ coequalizer.desc _ _ ≫ _ =
      s.act.app X ≫ F.map (T.η.app X) ≫ s.quotient (T.free.obj X) from coequalizer.π_desc_assoc ..]
    have bal : s.act.app (T.obj X) ≫ s.quotient (T.free.obj X) =
        F.map (T.μ.app X) ≫ s.quotient (T.free.obj X) := (s.balance (T.free.obj X)).symm
    rw [← s.act.naturality_assoc, bal]
    change F.map (T.map (T.η.app X)) ≫ F.map (T.μ.app X) ≫ _ = _
    rw [← Category.assoc, ← F.map_comp]
    rw [T.right_unit, F.map_id, Category.id_comp, Category.comp_id]

@[reassoc] theorem quotient_freeIso_hom (X : C) :
    s.quotient (T.free.obj X) ≫ (s.freeIso X).hom = s.act.app X := coequalizer.π_desc ..

/-- The extension actually factors the original functor through free algebras. -/
def factorIso : T.free ⋙ s.extension ≅ F :=
  NatIso.ofComponents s.freeIso fun {X Y} f => by
    apply (cancel_epi (s.quotient (T.free.obj X))).mp
    change _ ≫ s.map (T.free.map f) ≫ (s.freeIso Y).hom = _
    rw [s.quotient_map_assoc, s.quotient_freeIso_hom, ← Category.assoc, s.quotient_freeIso_hom]
    exact s.act.naturality f

end FunctorMonadAction
end CatLib

