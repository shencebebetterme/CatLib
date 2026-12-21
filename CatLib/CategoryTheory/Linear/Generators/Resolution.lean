/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:27:55 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Finite resolutions of the identity by generators -/
@[expose] public section
noncomputable section
namespace CatLib.SumGenerators
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {ι M D : Type*} [Category* M] [Preadditive M] [Category* D] [Preadditive D]
    {J : ι → M} {X Y Z : M}

structure Resolution (J : ι → M) (X : M) where
  n : ℕ
  idx : Fin n → ι
  p : ∀ i, X ⟶ J (idx i)
  j : ∀ i, J (idx i) ⟶ X
  total : ∑ i, p i ≫ j i = 𝟙 X
  retract : ∀ i, j i ≫ p i = 𝟙 _
  orth : ∀ i k, i ≠ k → j i ≫ p k = 0

def Generates (J : ι → M) : Prop := ∀ X, Nonempty (Resolution J X)

namespace Generates
variable (h : Generates J)
include h

theorem hom_ext (F : M ⥤ D) [F.Additive] {A : D} {f g : F.obj X ⟶ A}
    (e : ∀ i (a : J i ⟶ X), F.map a ≫ f = F.map a ≫ g) : f = g := by
  obtain ⟨d⟩ := h X
  rw [← id_comp f,← id_comp g,← F.map_id,← d.total,F.map_sum,
    Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [F.map_comp,assoc,assoc,e]

variable {F G : M ⥤ D} [F.Additive] [G.Additive]
variable (u : ∀ i, F.obj (J i) ⟶ G.obj (J i))
    (e : ∀ i j (a : J i ⟶ J j), F.map a ≫ u j = u i ≫ G.map a)

include e
omit [F.Additive] in
theorem extend_component (X : M) :
    ∃ v : F.obj X ⟶ G.obj X, ∀ i (a : J i ⟶ X), F.map a ≫ v = u i ≫ G.map a := by
  obtain ⟨d⟩ := h X
  refine ⟨∑ i, F.map (d.p i) ≫ u (d.idx i) ≫ G.map (d.j i),?_⟩
  intro i a
  rw [Preadditive.comp_sum]
  calc
    _ = ∑ j, u i ≫ G.map (a ≫ d.p j ≫ d.j j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← F.map_comp_assoc,← assoc a,G.map_comp,← assoc,e,assoc]
    _ = _ := by rw [← Preadditive.comp_sum,← G.map_sum,← Preadditive.comp_sum,d.total,comp_id]

def extend : F ⟶ G where
  app X := (h.extend_component u e X).choose
  naturality {X Y} f := by
    apply h.hom_ext F
    intro i a
    rw [← F.map_comp_assoc,(h.extend_component u e Y).choose_spec,← assoc,
      (h.extend_component u e X).choose_spec,assoc,G.map_comp]

theorem extend_app (i : ι) : (h.extend u e).app (J i) = u i := by
  simpa using! (h.extend_component u e (J i)).choose_spec i (𝟙 _)

omit e [G.Additive] in
theorem ext {a b : F ⟶ G} (w : ∀ i, a.app (J i) = b.app (J i)) : a = b := by
  ext X
  apply h.hom_ext F
  intro i f
  rw [a.naturality,b.naturality,w]

end Generates
end CatLib.SumGenerators
