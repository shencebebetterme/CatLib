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

section Scalars
variable {k} [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- Scalar endomorphisms are preserved by conjugation. -/
theorem bijective_algebraMap_end_of_iso {X Y : C} (e : X ≅ Y)
    (h : Function.Bijective (algebraMap k (End X))) :
    Function.Bijective (algebraMap k (End Y)) := by
  let a := endAlgEquivOfIso k e
  rw [show ⇑(algebraMap k (End Y)) = a ∘ algebraMap k (End X) from
    (funext a.commutes).symm]
  exact a.bijective.comp h

private theorem mapEnd_scalars (F : C ⥤ D) [F.Linear k] (X : C) :
    ⇑(algebraMap k (End (F.obj X))) = F.mapEnd X ∘ algebraMap k (End X) := by
  funext a
  apply End.ext
  change a • 𝟙 (F.obj X) = F.map (a • 𝟙 X)
  rw [F.map_smul, F.map_id]

/-- Reflection of scalar endomorphisms only needs faithfulness. -/
theorem bijective_algebraMap_end_of_faithful (F : C ⥤ D) [F.Linear k] [F.Faithful] (X : C)
    (h : Function.Bijective (algebraMap k (End (F.obj X)))) :
    Function.Bijective (algebraMap k (End X)) := by
  rw [mapEnd_scalars F X] at h
  refine ⟨h.injective.of_comp, fun f => ?_⟩
  obtain ⟨a, e⟩ := h.surjective (F.mapEnd X f)
  exact ⟨a, End.ext (F.map_injective (congrArg End.asHom e))⟩

variable (k)

/-- A fully faithful linear functor preserves and reflects scalar endomorphisms. -/
theorem bijective_algebraMap_end_map_iff (J : C ⥤ D) [J.Linear k] (ff : J.FullyFaithful) (X : C) :
    Function.Bijective (algebraMap k (End (J.obj X))) ↔
      Function.Bijective (algebraMap k (End X)) := by
  rw [mapEnd_scalars J X]
  exact (ff.mulEquivEnd X).bijective.of_comp_iff' (algebraMap k (End X))

end Scalars
end CatLib
