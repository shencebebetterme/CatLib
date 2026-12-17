/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:08:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorContraction
public import CatLib.CategoryTheory.Monoidal.TensorSymmetrizer

/-!
# Alternating products of commuting operators

A linear form that annihilates products ending in any member of a given
family also kills all their signed insertions. Thus when the last test
pairs to zero with the earlier factors, the alternating product has just
one surviving insertion, the one with the selected factor last.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {W : ℕ → C} {V X Y : C}

local notation "T" => tensorRight X
local notation "I" => (𝟙_ C)
local notation "A" => InvolutiveCrossing.neg (tensorCrossing X)
local notation "pwr" n => InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n


namespace OperatorFamily

/-- A product of `n` operators on the left-associated power `X^n`,
with the zeroth vector in the last slot. -/
def tensorWord : (n : ℕ) → (Fin n → OperatorFamily W X) → OperatorFamily W (pwr n)
  | 0, _ => unit W
  | n + 1, x => (tensorWord n (fun i => x i.succ)).product (x 0)

variable [Preadditive C] [MonoidalPreadditive C]

@[simp] theorem pre_neg (a : OperatorFamily W X) (f : Y ⟶ X) : a.pre (-f) = -a.pre f := by
  funext n
  change (tensorLeft (W n)).map (-f) ≫ a n = -((tensorLeft (W n)).map f ≫ a n)
  rw [Functor.map_neg, Preadditive.neg_comp]

variable [SymmetricCategory C]

/-- The recursive insertion splits into the original word and the
remaining insertions followed by a signed interchange. -/
theorem pre_insert_succ (n : ℕ) (a : OperatorFamily W (pwr (n+1))) (x : OperatorFamily W X) :
    (a.product x).pre ((A).insert (I) (n+1)) =
      (show OperatorFamily W (pwr (n+2)) from a.product x) +
        (show OperatorFamily W (pwr (n+2)) from
          ((a.pre ((A).insert (I) n)).product x).pre ((A).swap (pwr n))) := by
  erw [InvolutiveCrossing.insert, pre_add, pre_id, ← pre_comp, pre_product_left]
  rfl

end OperatorFamily

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [SymmetricCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {S : OperatorSystem k W}

namespace OperatorSystem

omit [MonoidalLinear k C] [MonoidalPreadditive C] in
theorem tensorWord_mem (n : ℕ) (x : Fin n → OperatorFamily W X)
    (hx : ∀ i, x i ∈ S.space X) : tensorWord n x ∈ S.space _ := by
  induction n with
  | zero => exact S.one
  | succ n ih => exact S.product (ih (fun i => x i.succ) (fun i => hx i.succ)) (hx 0)

omit [MonoidalLinear k C] in
/-- A negative crossing interchanges two commuting vectors with a minus sign. -/
theorem pre_alternating_swap (a : OperatorFamily W V) {x y : OperatorFamily W X}
    (hx : x ∈ S.space _) (hy : y ∈ S.space _) :
    ((a.product x).product y).pre ((A).swap V) = -((a.product y).product x) := by
  change ((a.product x).product y).pre (-rightSwap X V) = _
  rw [pre_neg, product_assoc, pre_comp, rightSwap, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← pre_comp, ← pre_product_right, ← S.comm hy hx,
    ← product_assoc]

variable {K : Type*} [AddCommGroup K] [Module k K]

/-- A functional that kills all admissible last factors also kills every
signed insertion of a word of admissible factors. -/
theorem insert_zero (P : OperatorFamily W X → Prop) (n : ℕ) (x : Fin (n+1) → OperatorFamily W X)
    (hx : ∀ i, x i ∈ S.space _) (hp : ∀ i, P (x i))
    (L : OperatorFamily W (pwr (n+1)) →ₗ[k] K)
    (hL : ∀ a z, a ∈ S.space (pwr n) → z ∈ S.space X → P z → L (a.product z) = 0) :
    L ((tensorWord (n+1) x).pre ((A).insert (I) n)) = 0 := by
  induction n with
  | zero =>
    rw [InvolutiveCrossing.insert, pre_id]
    exact hL _ _ S.one (hx 0) (hp 0)
  | succ n ih =>
    rw [tensorWord, pre_insert_succ (X := X) n, map_add, hL _ _ (tensorWord_mem _ _ (fun i => hx i.succ))
      (hx 0) (hp 0), zero_add]
    let R := (preLinear (W := W) k ((A).swap (pwr n))).comp
      (appendLinear k (pwr (n+1)) (x 0))
    refine ih (fun i => x i.succ) (fun i => hx i.succ) (fun i => hp i.succ) (L.comp R) ?_
    intro a z ha hz hpz
    change L (((a.product z).product (x 0)).pre ((A).swap (pwr n))) = 0
    rw [pre_alternating_swap a hz (hx 0), map_neg, hL _ _ (S.product ha (hx 0)) hz hpz, neg_zero]

/-- Expanding the alternating sum along the last slot when the other
entries in that column are zero. -/
theorem alternating_last (P : OperatorFamily W X → Prop) (n : ℕ)
    (x : Fin (n+1) → OperatorFamily W X) (hx : ∀ i, x i ∈ S.space _)
    (hp : ∀ i : Fin n, P (x i.succ))
    (L : OperatorFamily W (pwr (n+1)) →ₗ[k] K)
    (hL : ∀ a z, a ∈ S.space (pwr n) → z ∈ S.space X → P z → L (a.product z) = 0) :
    L ((tensorWord (n+1) x).pre ((A).sum (I) (n+1))) =
      L (((tensorWord n (fun i => x i.succ)).pre ((A).sum (I) n)).product (x 0)) := by
  rw [InvolutiveCrossing.sum, ← pre_comp, tensorWord, pre_product_left]
  cases n with
  | zero => rw [InvolutiveCrossing.insert, pre_id]; rfl
  | succ n =>
    rw [pre_insert_succ (X := X) n, add_pre, map_add]
    refine (congrArg₂ (· + ·) rfl ?_).trans (add_zero _)
    let R := (preLinear (W := W) k ((T).map ((A).sum (I) (n+1)))).comp
      ((preLinear k ((A).swap (pwr n))).comp (appendLinear k (pwr (n+1)) (x 0)))
    refine insert_zero P n (fun i => x i.succ) (fun i => hx i.succ) hp (L.comp R) ?_
    intro a z ha hz hpz
    change L ((((a.product z).product (x 0)).pre ((A).swap (pwr n))).pre
      ((A).sum (I) (n+1) ▷ X)) = 0
    rw [pre_alternating_swap a hz (hx 0), neg_pre, map_neg, ← pre_product_left,
      hL _ _ (S.pre (S.product ha (hx 0)) _) hz hpz, neg_zero]

end OperatorSystem
end CatLib
