/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:28:02 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AlgebraicFrame
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Tensor products of algebraic frames -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory MonoidalCategory MonoidalPreadditive

variable (k : Type*) [Field k] [CharZero k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A choice of simple decompositions for the tensor products of simples. -/
abbrev TensorFrames := ∀ i j : SimpleClass C, AlgebraicFrame k (i.rep ⊗ j.rep)

namespace AlgebraicFrame
variable {k C} (D : TensorFrames k C)

private theorem defined_pair {i j i' j' : SimpleClass C} {f : i.rep ⟶ i'.rep}
    {g : j.rep ⟶ j'.rep} (h : AlgScalar k f) (u : AlgScalar k g) :
    (D i j).Defined (D i' j') (f ⊗ₘ g) := by
  rcases h with rfl | ⟨rfl,a,ha,rfl⟩
  · rw [zero_tensor]
    exact defined_zero _ _
  rcases u with rfl | ⟨rfl,b,hb,rfl⟩
  · rw [tensor_zero]
    exact defined_zero _ _
  simpa [tensorHom_def] using ((D i j).defined_id.smul ha).smul hb

variable {X Y Z T : C}

/-- Resolve the two factors first, then resolve each tensor of simples. -/
def tensor (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) : AlgebraicFrame k (X ⊗ Y) where
  index := (i : A.index) × (j : B.index) × (D (A.label i) (B.label j)).index
  label t := (D (A.label t.1) (B.label t.2.1)).label t.2.2
  ι t := (D (A.label t.1) (B.label t.2.1)).ι t.2.2 ≫ (A.ι t.1 ⊗ₘ B.ι t.2.1)
  π t := (A.π t.1 ⊗ₘ B.π t.2.1) ≫ (D (A.label t.1) (B.label t.2.1)).π t.2.2
  total := by
    simp only [Fintype.sum_sigma, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (π _ _) (ι _ _)]
    simp only [← Preadditive.sum_comp, total, Category.id_comp,
      tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor, id_tensorHom_id]
  pairing := by
    rintro ⟨i,j,t⟩ ⟨p,q,s⟩
    dsimp
    rw [Category.assoc, ← Category.assoc (A.ι i ⊗ₘ B.ι j), tensorHom_comp_tensorHom]
    exact defined_pair D (A.pairing i p) (B.pairing j q) t s

variable {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {A' : AlgebraicFrame k Z} {B' : AlgebraicFrame k T}

/-- Tensor products of algebraic matrices are algebraic for the induced frames. -/
theorem Defined.tensor {f : X ⟶ Z} {g : Y ⟶ T} (h : A.Defined A' f) (u : B.Defined B' g) :
    (A.tensor D B).Defined (A'.tensor D B') (f ⊗ₘ g) := by
  rintro ⟨i,j,t⟩ ⟨p,q,s⟩
  dsimp only [AlgebraicFrame.tensor]
  rw [Category.assoc, ← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom,
    ← Category.assoc (A.ι i ⊗ₘ B.ι j), tensorHom_comp_tensorHom]
  exact defined_pair D (h i p) (u j q) t s

end AlgebraicFrame
end CatLib.Semisimple
