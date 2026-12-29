/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:32:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TensorObject

/-! # Tensor constraints on the actual modules

The associator reindexes the same three-factor basis. The left and
right unitors drop the unique coordinate of the vacuum representation.
Each of these matrices is an intertwiner for the whole divided action.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Generators
open CategoryTheory Matrix QuantumSL2Generator
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] {G : Generators k}

namespace UnitAction

variable (G)

local notation "U" => G.J G.one

variable {I : Type} [Fintype I] [DecidableEq I]
    (A : DividedOperators k I)
local notation "vac" => G.act G.one
local notation "T" => DividedOperators.tensor G.u

theorem vacuum_left_ops (g : QuantumSL2Generator) :
    (T vac A).ops g = (1 : Matrix U U k) ⊗ₖ A.ops g := by
  obtain ⟨he,hf,hk,hl⟩ := G.unit_ops
  cases g <;> simp only [DividedOperators.tensor,QuantumSL2.tensor,he,hf,hk,hl,
    zero_kronecker,zero_add]

theorem vacuum_right_ops (g : QuantumSL2Generator) :
    (T A vac).ops g = A.ops g ⊗ₖ (1 : Matrix U U k) := by
  obtain ⟨he,hf,hk,hl⟩ := G.unit_ops
  cases g <;> simp only [DividedOperators.tensor,QuantumSL2.tensor,he,hf,hk,hl,
    kronecker_zero,add_zero]

theorem vacuum_left_pow (d : RootOperator) (n : ℕ) :
    (T vac A).t d n = (1 : Matrix U U k) ⊗ₖ A.t d n := by
  rw [DividedOperators.tensor_t,Finset.sum_eq_single (0,n)]
  · cases d <;> simp [DividedOperators.term,G.unit_power,(G.unit_ops).2.2.2]
  · rintro ⟨r,s⟩ hrs hn
    have hr : r ≠ 0 := by
      intro e
      subst r
      simp at hrs
      exact hn (by simp [hrs])
    cases d <;> simp [DividedOperators.term,G.unit_power,hr]
  · simp

theorem vacuum_right_pow (d : RootOperator) (n : ℕ) :
    (T A vac).t d n = A.t d n ⊗ₖ (1 : Matrix U U k) := by
  rw [DividedOperators.tensor_t,Finset.sum_eq_single (n,0)]
  · cases d <;> simp [DividedOperators.term,G.unit_power,(G.unit_ops).2.2.1]
  · rintro ⟨r,s⟩ hrs hn
    have hs : s ≠ 0 := by
      intro e
      subst s
      simp at hrs
      exact hn (by simp [hrs])
    cases d <;> simp [DividedOperators.term,G.unit_power,hs]
  · simp

end UnitAction

namespace Summand

/-- A basis permutation which intertwines the operators gives a source isomorphism. -/
def permIso (X Y : Summand G) (e : Y.I ≃ X.I)
    (h : DividedIntertwines Y.act X.act ((1 : Matrix X.I X.I k).submatrix e id)) : X ≅ Y where
  hom := ⟨_,h⟩
  inv := ⟨_,h.reindex_inverse⟩
  hom_inv_id := Subtype.ext (DividedIntertwines.reindex_inv_hom e)
  inv_hom_id := Subtype.ext (DividedIntertwines.reindex_hom_inv e)

/-- The reassociation matrix in the category of arbitrary summands. -/
def tensorAssoc (X Y Z : Summand G) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  permIso _ _ (Equiv.prodAssoc X.I Y.I Z.I).symm (DividedIntertwines.id
    (tensorObj (tensorObj X Y) Z).act).associate

theorem permIntertwines {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (X : DividedOperators k I) (Y : DividedOperators k J) (e : J ≃ I)
    (h : ∀ g, Y.ops g = (X.ops g).submatrix e e)
    (ht : ∀ d n, Y.t d n = (X.t d n).submatrix e e)
    (hw : ∀ i, Y.wt i = X.wt (e i)) :
    DividedIntertwines Y X ((1 : Matrix I I k).submatrix e id) := by
  have aux (M : Matrix I I k) :
      M.submatrix e e * (1 : Matrix I I k).submatrix e id =
        (1 : Matrix I I k).submatrix e id * M := by
    rw [submatrix_mul_equiv,Matrix.mul_one]
    conv_lhs => rw [← Matrix.one_mul M,submatrix_mul _ _ e id id Function.bijective_id,
      submatrix_id_id]
  refine ⟨fun g => by rw [h]; exact aux _,fun d n => by rw [ht]; exact aux _,?_⟩
  intro i j hij
  have he : e i = j := by simpa [Matrix.one_apply] using hij
  rw [hw,he]

local notation "U" => G.J G.one

/-- Delete the unique basis index of the vacuum on the left. -/
def tensorLeftUnit (X : Summand G) : tensorObj (generator G G.one) X ≅ X := by
  let e := Equiv.uniqueProd X.I U
  have eq (M : Matrix X.I X.I k) : (1 : Matrix U U k) ⊗ₖ M = M.submatrix e e := by
    ext i j
    simp [Matrix.kroneckerMap_apply,e,Matrix.one_apply,Subsingleton.elim i.1 j.1]
  apply Iso.symm
  refine permIso _ _ e (permIntertwines X.act (tensorObj (generator G G.one) X).act e ?_ ?_ ?_)
  · exact fun g => (UnitAction.vacuum_left_ops G X.act g).trans (eq _)
  · exact fun d n => (UnitAction.vacuum_left_pow G X.act d n).trans (eq _)
  · intro i
    change (G.act G.one).wt i.1 + X.act.wt i.2 = X.act.wt i.2
    rw [G.unit_weight,zero_add]

variable (G) in
/-- The trivial right factor can be deleted on any based action. -/
theorem unitIntertwines {I : Type} [Fintype I] [DecidableEq I]
    (A : DividedOperators k I) :
    DividedIntertwines (DividedOperators.tensor G.u A (G.act G.one)) A
      ((1 : Matrix I I k).submatrix (Equiv.prodUnique I U) id) := by
  let e := Equiv.prodUnique I U
  have eq (M : Matrix I I k) : M ⊗ₖ (1 : Matrix U U k) = M.submatrix e e := by
    ext i j
    simp [Matrix.kroneckerMap_apply,e,Matrix.one_apply,Subsingleton.elim i.2 j.2]
  refine permIntertwines A _ e ?_ ?_ ?_
  · exact fun g => (UnitAction.vacuum_right_ops G A g).trans (eq _)
  · exact fun d n => (UnitAction.vacuum_right_pow G A d n).trans (eq _)
  · intro i
    change A.wt i.1 + (G.act G.one).wt i.2 = A.wt i.1
    rw [G.unit_weight,add_zero]

/-- Delete the unique basis index of the vacuum on the right. -/
def tensorRightUnit (X : Summand G) : tensorObj X (generator G G.one) ≅ X :=
  (permIso _ _ (Equiv.prodUnique X.I U) (unitIntertwines G X.act)).symm

theorem resolve_unit (G : Generators k) (L : Family k) (a : L.Label) :
    Resolution L (DividedOperators.tensor G.u (L.act a) (G.act G.one)) 1 := by
  let e := unitIntertwines G (L.act a)
  exact (Resolution.single L a).retract e e.reindex_inverse (DividedIntertwines.reindex_hom_inv _)

end Summand
end CatLib.QuantumSL2.Generators
