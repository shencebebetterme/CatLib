/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:33:51 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Change of object and change of source for endomorphism algebras -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

variable (k : Type*) [CommRing k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive E] [Linear k E]

/-- Conjugation by an isomorphism is linear over the ground ring. -/
def endAlgEquivOfIso {X Y : E} (e : X ≅ Y) : End X ≃ₐ[k] End Y where
  __ := e.conj
  map_add' a b := by
    apply End.ext
    simp [Preadditive.add_comp, Preadditive.comp_add]
  commutes' r := by
    apply End.ext
    simp [Algebra.algebraMap_eq_smul_one, Linear.smul_comp, Linear.comp_smul]

/-- Precomposition along an equivalence identifies the algebras of natural
endomorphisms, without choosing inverse images of individual objects. -/
def endAlgEquivOfPrecomp (e : C ≌ D) (F : D ⥤ E) :
    End F ≃ₐ[k] End (e.functor ⋙ F) where
  __ := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft C D E).obj e.functor)).mulEquivEnd F
  map_add' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

end CatLib
