/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:04:31 +08:00
-/
import Mathlib.LinearAlgebra.Matrix.Block
import CatLib.FusionCategory.Frobenius.AdicUnitRoots

/-! # Twisted direct sums in matrix coordinates

The block determinant argument adapts the one in
Results/Clauses/AbelianVarieties/Representations/DirectSums.lean
of constantterm/gln (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Matrix

variable {L H : Type} [NormedField L] [Group H] [TopologicalSpace H]
  {N d : ℕ} {r : Fin N → ℕ}

private theorem block_polynomial (M : (i : Fin N) → Matrix (Fin (r i)) (Fin (r i)) L) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have h : BlockTriangular (charmatrix (blockDiagonal' M)) Sigma.fst := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have ne : i ≠ j := ne_of_gt h
    rw [charmatrix_apply_ne _ _ _ (fun e => ne (congrArg Sigma.fst e)),
      blockDiagonal'_apply_ne M a b ne]
    simp
  rw [Matrix.charpoly,h.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype (β := fun j => Fin (r j)) i).symm]
  apply congrArg Matrix.det
  ext a b : 1
  change charmatrix (blockDiagonal' M) ⟨i,a⟩ ⟨i,b⟩ = charmatrix (M i) a b
  simp [charmatrix_apply,diagonal_apply]

/-- Reassemble continuous twists of the summands in the original
dimension. This also records the common kernel needed for descent. -/
theorem twisted_sum (dim : d = ∑ i, r i)
    (M : (i : Fin N) → H →* GL (Fin (r i)) L)
    (T : Fin N → H →* Lˣ)
    (c : ∀ i, Continuous fun g => (M i g).val) (t : ∀ i, Continuous fun g => (T i g).val) :
    ∃ A : H →* GL (Fin d) L, (Continuous fun g => (A g).val) ∧
      (∀ g, (∀ i, M i g = 1) → (∀ i, T i g = 1) → A g = 1) ∧
      ∀ g, (A g).val.charpoly.roots =
        ∑ i, ((T i g).val • (M i g).val).charpoly.roots := by
  let e : (Σ i : Fin N, Fin (r i)) ≃ Fin d := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma,Fintype.card_fin,dim])
  let B (g : H) := blockDiagonal' fun i => (T i g).val • (M i g).val
  let R := reindexAlgEquiv L L e
  let A : H →* Matrix (Fin d) (Fin d) L :=
    { toFun := fun g => R (B g)
      map_one' := by
        simp only [B,map_one,Units.val_one,one_smul]
        exact (congrArg R blockDiagonal'_one).trans (map_one _)
      map_mul' := fun g h => by
        simp only [B,map_mul,Units.val_mul,← smul_mul_smul_comm,blockDiagonal'_mul] }
  refine ⟨A.toHomUnits,?_,?_,?_⟩
  · have b : Continuous B := by
      refine continuous_matrix ?_
      intro i j
      simp only [B,blockDiagonal'_apply]
      split
      · exact (t _).smul ((c _).matrix_elem _ _)
      · exact continuous_const
    exact b.matrix_reindex e e
  · intro g mg tg
    apply Units.ext
    change R (B g) = 1
    simp only [B,mg,tg,Units.val_one,one_smul]
    exact (congrArg R blockDiagonal'_one).trans (map_one _)
  intro g
  change (reindex e e (B g)).charpoly.roots = _
  unfold B
  rw [charpoly_reindex,block_polynomial,Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ => (Matrix.charpoly_monic _).ne_zero)]
  rfl

end CatLib.Frobenius.Gln
