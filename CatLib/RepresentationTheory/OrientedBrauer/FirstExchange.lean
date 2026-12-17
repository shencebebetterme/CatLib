/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:07:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.PermutationAction
public import CatLib.RepresentationTheory.OrientedBrauer.WireExchange
public import Mathlib.GroupTheory.Perm.Fin

/-! # Exchanging the first strand with each of its successors -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Equiv InvolutiveCrossing AdjacentRelations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private def shift {n : ℕ} (g : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Perm.decomposeFin.symm (0,g)

private theorem shift_mul {n : ℕ} (g h : Perm (Fin n)) : shift (g*h) = shift g * shift h := by
  ext i
  cases i using Fin.cases <;> simp [shift]

private theorem shift_swap {n : ℕ} (i j : Fin n) :
    shift (swap i j) = swap i.succ j.succ := by
  apply Equiv.ext
  intro a
  cases a using Fin.cases with
  | zero =>
    rw [shift, Perm.decomposeFin_symm_apply_zero,
      swap_apply_of_ne_of_ne (Ne.symm i.succ_ne_zero) (Ne.symm j.succ_ne_zero)]
  | succ x =>
    simpa [shift] using (Fin.succ_injective n).map_swap i j x

variable {C : Type*} [Category* C] {T : C ⥤ C} (s : InvolutiveCrossing T) (Y : C)

private theorem permutation_shift (n : ℕ) (g : Perm (Fin n)) :
    (s.permutationAction Y (n+1) (shift g)).asHom =
      T.map (s.permutationAction Y n g).asHom := by
  have mem : g ∈ generated n (transposition n) := by rw [generated_transposition]; trivial
  induction mem using Submonoid.closure_induction_left with
  | one =>
    rw [shift,Perm.decomposeFin_symm_of_one,swap_self]
    change (s.permutationAction Y (n+1) 1).asHom = _
    rw [map_one,map_one,End.one_asHom,End.one_asHom,T.map_id]
  | mul_left a ha b _ ih =>
    obtain ⟨i,hi,rfl⟩ := ha
    have e : shift (transposition n i) = transposition (n+1) (i+1) := by
      rw [transposition,dite_eq_left hi,shift_swap,transposition,dite_eq_left (by omega)]
      rfl
    rw [shift_mul,map_mul,map_mul,End.mul_asHom,End.mul_asHom,e,
      permutationAction_adjacent _ _ _ _ hi,permutationAction_adjacent _ _ _ _ (by omega),
      T.map_comp,ih]
    rfl

private theorem permutation_head (n : ℕ) :
    (s.permutationAction Y (n+2) (swap 0 (0 : Fin (n+1)).succ)).asHom =
      s.swap (power T Y n) := by
  have h := s.permutationAction_adjacent Y (n+2) 0 (by omega)
  rw [transposition,dite_eq_left (by omega)] at h
  exact h

private theorem permutation_next (n : ℕ) (i : Fin n) :
    (s.permutationAction Y (n+2) (swap 0 i.succ.succ)).asHom =
      s.swap (power T Y n) ≫
      T.map (s.permutationAction Y (n+1) (swap 0 i.succ)).asHom ≫
      s.swap (power T Y n) := by
  have e : swap 0 i.succ.succ =
      swap 0 (0 : Fin (n+1)).succ * swap (0 : Fin (n+1)).succ i.succ.succ *
        swap 0 (0 : Fin (n+1)).succ := by
    rw [mul_swap_eq_swap_mul (swap 0 (0 : Fin (n+1)).succ) (0 : Fin (n+1)).succ i.succ.succ,swap_apply_right,
      swap_apply_of_ne_of_ne i.succ.succ_ne_zero (Fin.succ_injective _ |>.ne i.succ_ne_zero),
      mul_assoc,swap_mul_self,mul_one]
  rw [e,← shift_swap,map_mul,map_mul,End.mul_asHom,End.mul_asHom,permutation_shift,
    permutation_head]

variable [MonoidalCategory C] [SymmetricCategory C]

def leftCrossing (X : C) : InvolutiveCrossing (tensorLeft X) where
  swap Y := exchange X X Y
  natural f := exchange_natural X X f
  square Y := exchange_cancel X X Y
  braid Y := (exchange_braid X X X Y).symm

variable [Preadditive C] [MonoidalPreadditive C]

/-- Sum of the exchanges of the first slot with another of the prefix slots. -/
def exchangeSum (X Y : C) (n : ℕ) :
    power (tensorLeft X) Y (n+1) ⟶ power (tensorLeft X) Y (n+1) :=
  ∑ i : Fin n, ((leftCrossing X).permutationAction Y (n+1) (swap 0 i.succ)).asHom

omit [MonoidalPreadditive C] in
theorem exchangeSum_zero (X Y : C) : exchangeSum X Y 0 = 0 := by simp [exchangeSum]

theorem exchangeSum_succ (X Y : C) (n : ℕ) :
    exchangeSum X Y (n+1) =
      exchange X X (power (tensorLeft X) Y n) +
      exchange X X (power (tensorLeft X) Y n) ≫ X ◁ exchangeSum X Y n ≫
        exchange X X (power (tensorLeft X) Y n) := by
  unfold exchangeSum
  rw [Fin.sum_univ_succ,permutation_head]
  rw [show X ◁ ∑ i : Fin n, ((leftCrossing X).permutationAction Y (n+1) (swap 0 i.succ)).asHom =
    ∑ i : Fin n, X ◁ ((leftCrossing X).permutationAction Y (n+1) (swap 0 i.succ)).asHom from
      (tensorLeft X).map_sum _ _,Preadditive.sum_comp,Preadditive.comp_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => permutation_next (leftCrossing X) _ n i

end CatLib.OrientedBrauer
