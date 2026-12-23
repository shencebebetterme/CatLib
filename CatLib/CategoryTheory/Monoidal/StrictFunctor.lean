/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:47:27 +08:00
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Strict monoidal functors and their strict inverses -/

@[expose] public section
namespace CatLib
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

def IsIdentityMap {X Y : C} (f : X ⟶ Y) : Prop := ∃ e : X = Y, f = eqToHom e

namespace IsIdentityMap
variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem id (X : C) : IsIdentityMap (𝟙 X) := ⟨rfl,rfl⟩

theorem map (h : IsIdentityMap f) (F : C ⥤ D) : IsIdentityMap (F.map f) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,F.map_id _⟩

theorem comp (h : IsIdentityMap f) (k : IsIdentityMap g) : IsIdentityMap (f ≫ g) := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := k
  exact ⟨rfl,id_comp _⟩

theorem cancel_right (k : IsIdentityMap g) (h : IsIdentityMap (f ≫ g)) : IsIdentityMap f := by
  obtain ⟨rfl,rfl⟩ := k
  simpa using h

theorem inverse {g : Y ⟶ X} (h : IsIdentityMap f) (e : f ≫ g = 𝟙 _) : IsIdentityMap g := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,by simpa using e⟩

theorem reflect (F : C ⥤ D) [F.Faithful] (i : Function.Injective F.obj)
    (h : IsIdentityMap (F.map f)) : IsIdentityMap f := by
  obtain ⟨e,t⟩ := h
  exact ⟨i e,F.map_injective (by rw [t,eqToHom_map])⟩

theorem tensor [MonoidalCategory C] {U V : C} {k : U ⟶ V}
    (h : IsIdentityMap f) (l : IsIdentityMap k) : IsIdentityMap (f ⊗ₘ k) := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := l
  exact ⟨rfl,by simp⟩

end IsIdentityMap

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

structure StrictMonoidal (F : C ⥤ D) [F.Monoidal] : Prop where
  unit : IsIdentityMap (ε F)
  tensor (X Y : C) : IsIdentityMap (μ F X Y)

namespace StrictMonoidal

theorem comp {F : C ⥤ D} {G : D ⥤ E} [F.Monoidal] [G.Monoidal]
    (h : StrictMonoidal F) (k : StrictMonoidal G) : StrictMonoidal (F ⋙ G) :=
  ⟨k.unit.comp (h.unit.map G),fun X Y => (k.tensor _ _).comp ((h.tensor X Y).map G)⟩

theorem inverse (e : IsoCat C D) [e.toEquivalence.functor.Monoidal] (h : StrictMonoidal e.toEquivalence.functor) :
    letI := e.toEquivalence.inverseMonoidal
    StrictMonoidal e.toEquivalence.inverse := by
  let := e.toEquivalence.inverseMonoidal
  have c (X : D) : IsIdentityMap (e.toEquivalence.counitIso.hom.app X) :=
    ⟨congrArg (fun F : D ⥤ D => F.obj X) e.counit_eq,eqToHom_app e.counit_eq X⟩
  have i : Function.Injective e.toEquivalence.functor.obj := e.objEquiv.injective
  constructor
  · apply IsIdentityMap.reflect _ i
    apply (c _).cancel_right
    rw [Equivalence.functor_map_ε_inverse_comp_counitIso_hom_app]
    exact h.unit.inverse (Functor.Monoidal.ε_η _)
  · intro X Y
    apply IsIdentityMap.reflect _ i
    apply (c _).cancel_right
    rw [Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
    exact ((h.tensor _ _).inverse (Functor.Monoidal.μ_δ _ _ _)).comp ((c X).tensor (c Y))

end StrictMonoidal
end CatLib
