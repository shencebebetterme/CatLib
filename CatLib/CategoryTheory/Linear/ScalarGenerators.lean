/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:28:25 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Extending natural transformations from orthogonal scalar generators

A finite resolution of each identity suffices. The resolutions may have
redundant summands and the scalar ring need not be a field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (k : Type*) [CommRing k] [Linear k C] {I : Type*} (V : I → C)

structure ScalarGenerators where
  scalar (i : I) (f : V i ⟶ V i) : ∃ c : k, f = c • 𝟙 (V i)
  orthogonal {i j : I} : i ≠ j → ∀ f : V i ⟶ V j, f = 0
  count : C → ℕ
  label (X : C) : Fin (count X) → I
  proj (X : C) (a : Fin (count X)) : X ⟶ V (label X a)
  incl (X : C) (a : Fin (count X)) : V (label X a) ⟶ X
  total (X : C) : ∑ a, proj X a ≫ incl X a = 𝟙 X

namespace ScalarGenerators
variable {k V} (s : ScalarGenerators k V) {F G : C ⥤ D} [F.Additive] [G.Additive]
  (t : ∀ i, F.obj (V i) ⟶ G.obj (V i))

def component (X : C) : F.obj X ⟶ G.obj X :=
  ∑ a, F.map (s.proj X a) ≫ t (s.label X a) ≫ G.map (s.incl X a)

omit [F.Additive] in
theorem reconstruction (p : F ⟶ G) (X : C) :
    s.component (fun i => p.app (V i)) X = p.app X := by
  unfold component
  simp only [p.naturality_assoc,← G.map_comp,← Preadditive.comp_sum,← G.map_sum,
    s.total,G.map_id,comp_id]

include s in
omit [F.Additive] in
theorem ext {p q : F ⟶ G} (h : ∀ i, p.app (V i) = q.app (V i)) : p = q := by
  apply NatTrans.ext
  funext X
  rw [← s.reconstruction p,← s.reconstruction q,funext h]

variable [Linear k D] [F.Linear k] [G.Linear k]
include s

theorem on_labels {i j : I} (f : V i ⟶ V j) :
    F.map f ≫ t j = t i ≫ G.map f := by
  by_cases h : i = j
  · subst j
    obtain ⟨c,rfl⟩ := s.scalar i f
    simp
  · simp [s.orthogonal h f]

theorem on_inclusion {i : I} {X : C} (f : V i ⟶ X) :
    F.map f ≫ s.component t X = t i ≫ G.map f := by
  unfold component
  rw [Preadditive.comp_sum]
  simp only [← F.map_comp_assoc]
  simp only [← assoc,s.on_labels t]
  simp only [assoc,← G.map_comp,← Preadditive.comp_sum,← G.map_sum,s.total,comp_id]

def extend : F ⟶ G where
  app := s.component t
  naturality X Y f := by
    calc
      _ = F.map (∑ a, s.proj X a ≫ s.incl X a) ≫ F.map f ≫ s.component t Y := by
        rw [s.total,F.map_id,id_comp]
      _ = _ := by
        rw [F.map_sum,Preadditive.sum_comp]
        apply Eq.trans _ (Preadditive.sum_comp _ _ _).symm
        apply Finset.sum_congr rfl
        intro a _
        rw [F.map_comp,assoc,← F.map_comp_assoc (s.incl X a),s.on_inclusion,
          assoc,assoc,
          ← G.map_comp]

theorem extend_app (i : I) : (s.extend t).app (V i) = t i := by
  simpa only [extend,F.map_id,G.map_id,id_comp,comp_id] using s.on_inclusion t (𝟙 (V i))

end ScalarGenerators
end CatLib
