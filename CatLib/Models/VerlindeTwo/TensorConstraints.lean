/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:32:17 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorBifunctor

/-! # Tensor constraints on the actual modules

The associator reindexes the same three-factor basis. The left and
right unitors drop the unique coordinate of the vacuum representation.
Each of these matrices is an intertwiner for the whole divided action.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory Matrix QuantumSL2Generator Weight
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] {q : k} {hq : IsPrimitiveRoot q 8}

instance vacuumUnique : Unique (BasisIndex vacuum) := inferInstanceAs (Unique (Fin 1))

namespace DividedOperators

local notation "U" => BasisIndex vacuum

private theorem vacuum_action (q : k) :
    action q vacuum E = 0 ∧ action q vacuum F = 0 ∧
    action q vacuum K = 1 ∧ action q vacuum Kinv = 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;>
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0] <;> simp [action,torus,highest]

private theorem vacuum_power (hq : IsPrimitiveRoot q 8) (d : RootOperator) (n : ℕ) :
    dividedPower hq vacuum d n = if n = 0 then 1 else 0 := by
  obtain ⟨he,hf,_⟩ := vacuum_action q
  cases n with
  | zero => simp [dividedPower,QuantumGroup.normalizedPower]
  | succ n =>
    cases d <;> simp [dividedPower,QuantumGroup.normalizedPower,RootOperator.gen,he,hf,pow_succ]

theorem vacuum_weight (i : U) : basisWeight vacuum i = 0 := by
  rw [Subsingleton.elim i 0]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]
    (hq : IsPrimitiveRoot q 8) (A : DividedOperators k I)
local notation "vac" => dividedAction hq vacuum
local notation "T" => tensor (parameter hq)

theorem vacuum_left_ops (g : QuantumSL2Generator) :
    (T vac A).ops g = (1 : Matrix U U k) ⊗ₖ A.ops g := by
  obtain ⟨he,hf,hk,hl⟩ := vacuum_action q
  cases g <;> simp only [tensor,dividedAction,VerlindeTwo.tensor,he,hf,hk,hl,
    zero_kronecker,zero_add]

theorem vacuum_right_ops (g : QuantumSL2Generator) :
    (T A vac).ops g = A.ops g ⊗ₖ (1 : Matrix U U k) := by
  obtain ⟨he,hf,hk,hl⟩ := vacuum_action q
  cases g <;> simp only [tensor,dividedAction,VerlindeTwo.tensor,he,hf,hk,hl,
    kronecker_zero,add_zero]

theorem vacuum_left_pow (d : RootOperator) (n : ℕ) :
    (T vac A).t d n = (1 : Matrix U U k) ⊗ₖ A.t d n := by
  rw [tensor_t,Finset.sum_eq_single (0,n)]
  · cases d <;> simp [term,dividedAction,vacuum_power,(vacuum_action q).2.2.2]
  · rintro ⟨r,s⟩ hrs hn
    have hr : r ≠ 0 := by
      intro e
      subst r
      simp at hrs
      exact hn (by simp [hrs])
    cases d <;> simp [term,dividedAction,vacuum_power,hr]
  · simp

theorem vacuum_right_pow (d : RootOperator) (n : ℕ) :
    (T A vac).t d n = A.t d n ⊗ₖ (1 : Matrix U U k) := by
  rw [tensor_t,Finset.sum_eq_single (n,0)]
  · cases d <;> simp [term,dividedAction,vacuum_power,(vacuum_action q).2.2.1]
  · rintro ⟨r,s⟩ hrs hn
    have hs : s ≠ 0 := by
      intro e
      subst s
      simp at hrs
      exact hn (by simp [hrs])
    cases d <;> simp [term,dividedAction,vacuum_power,hs]
  · simp

end DividedOperators

namespace Summand

/-- A basis permutation which intertwines the operators gives a source isomorphism. -/
def permIso (X Y : Summand hq) (e : Y.I ≃ X.I)
    (h : DividedIntertwines Y.act X.act ((1 : Matrix X.I X.I k).submatrix e id)) : X ≅ Y where
  hom := ⟨_,h⟩
  inv := ⟨_,h.reindex_inverse⟩
  hom_inv_id := Subtype.ext (DividedIntertwines.reindex_inv_hom e)
  inv_hom_id := Subtype.ext (DividedIntertwines.reindex_hom_inv e)

/-- The reassociation matrix in the category of arbitrary summands. -/
def tensorAssoc (X Y Z : Summand hq) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  permIso _ _ (Equiv.prodAssoc X.I Y.I Z.I).symm (DividedIntertwines.id
    (tensorObj (tensorObj X Y) Z).act).associate

theorem permIntertwines (X Y : Summand hq) (e : Y.I ≃ X.I)
    (h : ∀ g, Y.act.ops g = (X.act.ops g).submatrix e e)
    (ht : ∀ d n, Y.act.t d n = (X.act.t d n).submatrix e e)
    (hw : ∀ i, Y.act.wt i = X.act.wt (e i)) :
    DividedIntertwines Y.act X.act ((1 : Matrix X.I X.I k).submatrix e id) := by
  have aux (M : Matrix X.I X.I k) :
      M.submatrix e e * (1 : Matrix X.I X.I k).submatrix e id =
        (1 : Matrix X.I X.I k).submatrix e id * M := by
    rw [submatrix_mul_equiv,Matrix.mul_one]
    conv_lhs => rw [← Matrix.one_mul M,submatrix_mul _ _ e id id Function.bijective_id,
      submatrix_id_id]
  refine ⟨fun g => by rw [h]; exact aux _,fun d n => by rw [ht]; exact aux _,?_⟩
  intro i j hij
  have he : e i = j := by simpa [Matrix.one_apply] using hij
  rw [hw,he]

local notation "U" => BasisIndex vacuum

/-- Delete the unique basis index of the vacuum on the left. -/
def tensorLeftUnit (X : Summand hq) : tensorObj (alcove hq vacuum) X ≅ X := by
  let e := Equiv.uniqueProd X.I U
  have eq (M : Matrix X.I X.I k) : (1 : Matrix U U k) ⊗ₖ M = M.submatrix e e := by
    ext i j
    simp [Matrix.kroneckerMap_apply,e,Matrix.one_apply,Subsingleton.elim i.1 j.1]
  apply Iso.symm
  refine permIso _ _ e (permIntertwines X (tensorObj (alcove hq vacuum) X) e ?_ ?_ ?_)
  · exact fun g => (DividedOperators.vacuum_left_ops hq X.act g).trans (eq _)
  · exact fun d n => (DividedOperators.vacuum_left_pow hq X.act d n).trans (eq _)
  · intro i
    change basisWeight vacuum i.1 + X.act.wt i.2 = X.act.wt i.2
    rw [DividedOperators.vacuum_weight,zero_add]

/-- Delete the unique basis index of the vacuum on the right. -/
def tensorRightUnit (X : Summand hq) : tensorObj X (alcove hq vacuum) ≅ X := by
  let e := Equiv.prodUnique X.I U
  have eq (M : Matrix X.I X.I k) : M ⊗ₖ (1 : Matrix U U k) = M.submatrix e e := by
    ext i j
    simp [Matrix.kroneckerMap_apply,e,Matrix.one_apply,Subsingleton.elim i.2 j.2]
  apply Iso.symm
  refine permIso _ _ e (permIntertwines X (tensorObj X (alcove hq vacuum)) e ?_ ?_ ?_)
  · exact fun g => (DividedOperators.vacuum_right_ops hq X.act g).trans (eq _)
  · exact fun d n => (DividedOperators.vacuum_right_pow hq X.act d n).trans (eq _)
  · intro i
    change X.act.wt i.1 + basisWeight vacuum i.2 = X.act.wt i.1
    rw [DividedOperators.vacuum_weight,add_zero]

end Summand
end CatLib.VerlindeTwo
