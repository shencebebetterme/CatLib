/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:44:22 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Reflection
public import CatLib.FusionCategory.Connection.EdgeGauge

/-! # The antipodal symmetry and quadratic equations of normalized squares -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- Weights are attached to the horizontal intermediate vertex. In this
normalization rotation through two edges leaves the square unchanged. -/
structure WeightedCells (R : I → I → Prop) (d : I → k) where
  S : I → I → I → I → k
  zero : ∀ x j v z, ¬ (R x j ∧ R x v ∧ R v z ∧ R j z) → S x j v z = 0
  rotate : ∀ x j v z, R x j → R x v → R v z → R j z → S x j v z = S z v j x
  pair : ∀ x j l z, R x j → R j z → R x l → R l z →
    ∑ v, S x j v z * S l x z v = if j = l then d x * d z else 0

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {V : I → C} {X G : C ⥤ C} {R : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G R)
    [X.Additive] [G.Additive] [X.Linear k] [G.Linear k]
    (χ : G ⋙ X ≅ X ⋙ G) (a : X ⊣ X) (u : G ⊣ G)
    (fc : FlatCap χ a.counit) (gc : FlatCap χ.symm u.counit)
    (d : I → k) (nz : ∀ x, d x ≠ 0) (e : h.Normalized b a d) (f : g.Normalized b u d)

/-- A pair of normalized translations with compatible counits gives the
numerical data without a positivity or a unitarity assumption. -/
def weightedCells : WeightedCells R d where
  S x j v z := d j * cell b h g χ x j v z
  zero x j v z p := by rw [cell_zero b h g χ x j v z p,mul_zero]
  rotate x j v z xj xv vz jz := by
    have m := cell_bend b h g χ a fc v z x j
    have n := cell_bend b g h χ.symm u gc x v j z
    rw [e v z vz,e x j xj] at m
    rw [f x v xv,f j z jz,show χ.symm.symm = χ from rfl] at n
    apply mul_left_cancel₀ (nz z)
    linear_combination -d v * m - d j * n
  pair x j l z xj jz xl _ := by
    apply mul_left_cancel₀ (nz l)
    rw [Finset.mul_sum]
    trans (d j * d x * d z) *
      ∑ v, cell b h g χ x j v z * cell b g h χ.symm x v l z
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases vz : R v z
      · have m := cell_bend b h g χ a fc x l v z
        rw [e x l xl,e v z vz] at m
        linear_combination d j * d x * cell b h g χ x j v z * m
      · simp only [cell_zero b h g χ x j v z (fun t => vz t.2.2.1),mul_zero,zero_mul]
    · rw [cell_orthogonal b h g χ x j l z xj jz]
      split
      · subst l
        ring
      simp


end CatLib.Connection
