/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:14:41 +08:00
-/
module

public import CatLib.ModularFunctor.PointedCongruence

/-! # Fixed-degree sums on split presentations

The chosen total order on the disjoint union need not list the first
block first. A representing matrix allows the two blocks to be evaluated
independently in their own orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
open Matrix AbelianThreeCocycle ModularFunctor.GradedSurgery
open scoped Classical

variable {k L G ι κ : Type*} [Field k] [CommGroup L] [Fintype L] [CommGroup G]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [LinearOrder (ι ⊕ κ)]
  {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (q : PreMetricForm k L)
local notation "W" => colourWeight (fun x => (q.q x : k)) (pointedS q)

theorem colourWeight_blocks (ha : A.IsSymm) (hb : B.IsSymm) (x : ι ⊕ κ → L) :
    W (fromBlocks A 0 0 B) x = W A (x ∘ Sum.inl) * W B (x ∘ Sum.inr) := by
  obtain ⟨M,hm⟩ := exists_representsQuadratic q.toQuadraticForm x
  have hma : RepresentsQuadratic q.toQuadraticForm (x ∘ Sum.inl) (M.submatrix Sum.inl Sum.inl) :=
    ⟨fun i => hm.diag _, fun i j => hm.sym _ _⟩
  have hmb : RepresentsQuadratic q.toQuadraticForm (x ∘ Sum.inr) (M.submatrix Sum.inr Sum.inr) :=
    ⟨fun i => hm.diag _, fun i j => hm.sym _ _⟩
  have hs : (fromBlocks A 0 0 B).IsSymm := by
    rw [IsSymm, fromBlocks_transpose, ha.eq, hb.eq, transpose_zero, transpose_zero]
  rw [q.colourWeight_eq_powerPair hs hm, q.colourWeight_eq_powerPair ha hma,
    q.colourWeight_eq_powerPair hb hmb]
  simp only [powerPair, Fintype.prod_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zpow_zero, Finset.prod_const_one,
    one_mul, mul_one, submatrix_apply, Units.val_mul]

theorem colourSector_blocks (d : L →* G) (ha : A.IsSymm) (hb : B.IsSymm)
    (y : ι → G) (z : κ → G) :
    q.colourSector d (fromBlocks A 0 0 B) (Sum.elim y z) =
      q.colourSector d A y * q.colourSector d B z := by
  unfold colourSector sector
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let : DecidableEq (ι ⊕ κ) := LinearOrder.toDecidableEq
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ L) _ _ fun x => ?_
  have eq : d ∘ x = Sum.elim y z ↔
      d ∘ (x ∘ Sum.inl) = y ∧ d ∘ (x ∘ Sum.inr) = z := by
    simp only [funext_iff, Sum.forall, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  rw [q.colourWeight_blocks ha hb]
  change (if d ∘ x = Sum.elim y z then _ else _) =
    (if d ∘ (x ∘ Sum.inl) = y then W A (x ∘ Sum.inl) else 0) *
      (if d ∘ (x ∘ Sum.inr) = z then W B (x ∘ Sum.inr) else 0)
  by_cases h : d ∘ (x ∘ Sum.inl) = y <;> simp [eq, h, mul_ite]

end CatLib.PreMetricForm
