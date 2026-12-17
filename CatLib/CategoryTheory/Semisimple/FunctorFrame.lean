/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:39:38 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AlgebraicFrame
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Simple frames for an additive linear functor -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- A chosen simple decomposition of the image of each simple representative. -/
abbrev ImageFrames := ∀ i : SimpleClass C, AlgebraicFrame k (F.obj i.rep)

namespace AlgebraicFrame
variable {k} (P : ImageFrames k F)

private theorem defined_simple_map {i j : SimpleClass C} {f : i.rep ⟶ j.rep}
    (h : AlgScalar k f) : (P i).Defined (P j) (F.map f) := by
  rcases h with rfl | ⟨rfl,a,ha,rfl⟩
  · rw [F.map_zero]
    exact defined_zero _ _
  simpa using (P i).defined_id.smul ha

variable {X Y : C}

/-- Decompose the source, apply the functor, then decompose the images. -/
def map (A : AlgebraicFrame k X) : AlgebraicFrame k (F.obj X) where
  index := (i : A.index) × (P (A.label i)).index
  label t := (P (A.label t.1)).label t.2
  ι t := (P (A.label t.1)).ι t.2 ≫ F.map (A.ι t.1)
  π t := F.map (A.π t.1) ≫ (P (A.label t.1)).π t.2
  total := by
    simp only [Fintype.sum_sigma, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (π _ _) (ι _ _)]
    simp only [← Preadditive.sum_comp, total, Category.id_comp, ← F.map_comp,
      ← F.map_sum, F.map_id]
  pairing := by
    rintro ⟨i,t⟩ ⟨j,s⟩
    dsimp
    rw [Category.assoc, ← Category.assoc (F.map _), ← F.map_comp]
    exact defined_simple_map F P (A.pairing i j) t s

/-- With these choices every algebraic matrix maps to an algebraic matrix. -/
theorem Defined.map {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {f : X ⟶ Y} (h : A.Defined B f) :
    (A.map F P).Defined (B.map F P) (F.map f) := by
  rintro ⟨i,t⟩ ⟨j,s⟩
  dsimp only [AlgebraicFrame.map]
  rw [Category.assoc, ← Category.assoc (F.map f), ← F.map_comp,
    ← Category.assoc (F.map _), ← F.map_comp]
  exact defined_simple_map F P (h i j) t s

theorem Defined.sub {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {f g : X ⟶ Y} (h : A.Defined B f) (u : A.Defined B g) : A.Defined B (f - g) := by
  intro i j
  simpa [sub_eq_add_neg] using (h i j).add ((u i j).smul (show (-1 : k) ∈
    algebraicClosure ℚ k from neg_mem (one_mem _)))

end AlgebraicFrame
end CatLib.Semisimple
