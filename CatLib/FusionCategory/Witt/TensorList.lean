/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:02:53 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Cancellation

/-! # Iterated Deligne products as Witt representatives -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}

namespace Model

/-- A concrete iterated product, with the head as the last tensor factor. -/
def tensorList : List (Model k) → Model k
  | [] => vec k
  | X :: L => (tensorList L).tensor X

@[simp] theorem tensorList_class (L : List (Model k)) :
    classOf (tensorList L) = (L.map classOf).sum := by
  induction L with
  | nil => exact vec_zero (k:=k)
  | cons X L ih =>
    rw [tensorList,tensor_class,ih,List.map_cons,List.sum_cons,add_comm]

theorem tensorList_dim (L : List (Model k)) :
    fusionGlobalFPDim (C:=(tensorList L).C) k =
      (L.map fun X => fusionGlobalFPDim (C:=X.C) k).prod := by
  induction L with
  | nil => exact FiniteVectorSpaces.fusionGlobalFPDim_eq_one k
  | cons X L ih =>
    rw [List.map_cons,List.prod_cons,mul_comm,← ih]
    exact ((tensorList L).tensorProduct X).globalFPDim.symm

/-- The categorical n-th power, including the empty product. -/
abbrev tensorPower (X : Model k) (n : ℕ) := tensorList (List.replicate n X)

@[simp] theorem tensorPower_class (X : Model k) (n : ℕ) :
    classOf (X.tensorPower n) = n • classOf X := by
  rw [tensorPower,tensorList_class,List.map_replicate,List.sum_replicate]

@[simp] theorem tensorPower_dim (X : Model k) (n : ℕ) :
    fusionGlobalFPDim (C:=(X.tensorPower n).C) k = fusionGlobalFPDim (C:=X.C) k ^ n := by
  rw [tensorPower,tensorList_dim,List.map_replicate,List.prod_replicate]

end Model
end CatLib.Witt
