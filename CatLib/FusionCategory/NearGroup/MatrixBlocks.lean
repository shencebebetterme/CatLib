/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:20:57 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Shape

/-! # Matrices split into equal-size blocks by a choice of coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open Matrix
set_option backward.isDefEq.respectTransparency false

variable {M G D k : Type} (coord : G × D ≃ M) (A : Matrix M M k)

/-- A matrix block indexed by a row and a column in the first coordinate. -/
def block (i j : G) : Matrix D D k := Matrix.of fun a b => A (coord (i,a)) (coord (j,b))

theorem block_apply (i j : G) (a b : D) :
    block coord A i j a b = A (coord (i,a)) (coord (j,b)) := rfl

theorem block_ext {A B : Matrix M M k}
    (h : ∀ i j, block coord A i j = block coord B i j) : A = B := by
  ext u v
  obtain ⟨⟨i,a⟩,rfl⟩ := coord.surjective u
  obtain ⟨⟨j,b⟩,rfl⟩ := coord.surjective v
  exact congrFun (congrFun (h i j) a) b

theorem block_transpose (i j : G) :
    block coord Aᵀ i j = (block coord A j i)ᵀ := rfl

variable [CommRing k]

theorem block_smul (c : k) (i j : G) :
    block coord (c • A) i j = c • block coord A i j := by rfl

theorem block_one [DecidableEq M] [DecidableEq G] [DecidableEq D] (i j : G) :
    block coord (1 : Matrix M M k) i j = if i = j then 1 else 0 := by
  ext a b
  by_cases h : i = j <;> simp [block,Matrix.one_apply,h]

theorem block_diagonal [DecidableEq M] [DecidableEq G] [DecidableEq D]
    (v : M → k) (i j : G) :
    block coord (diagonal v) i j =
      if i = j then diagonal (fun a => v (coord (i,a))) else 0 := by
  ext a b
  by_cases h : i = j <;> simp [block,Matrix.diagonal_apply,h]

theorem block_mul [Fintype G] [Fintype M] [Fintype D] (B : Matrix M M k) (i j : G) :
    block coord (A * B) i j = ∑ r, block coord A i r * block coord B r j := by
  ext a b
  rw [block_apply,Matrix.mul_apply,← Equiv.sum_comp coord,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.mul_apply,block_apply]

end CatLib.FusionMultiplicity.NearGroup
