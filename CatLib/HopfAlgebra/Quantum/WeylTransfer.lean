/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:11:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylWord

/-! # Transport of simple generators by quantum Weyl words

If a word transports the two families of divided powers and the
corresponding degree coordinate, then it also transports the quantum
reflection. Applied to a rank-two word this gives its braid relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} (hX : X.HasIntegralWeights)

/-- Exact transport of all divided powers at the source node to those at the target. -/
def Transfers (l : List ι) (i j : ι) : Prop :=
  ∀ (s : Half) (n : ℕ), (word X hX l).conj (X.obj.ρ (dp D s i n)) = X.obj.ρ (dp D s j n)

namespace Transfers

theorem nil (i : ι) : Transfers hX [] i i := fun _ _ => rfl

theorem disconnected {i j : ι} (hij : i ≠ j) (h : D.A j i = 0) :
    Transfers hX [j] i i := by
  intro s n
  rw [word_conj_dp, rootVector_singleton, reflectedDP_of_zero D (Ne.symm hij) h]

variable {hX} {l m : List ι} {i j u : ι}

theorem append (h : Transfers hX l j u) (g : Transfers hX m i j) :
    Transfers hX (l ++ m) i u := by
  intro s n
  rw [word_append, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, g s n, h s n]

theorem apply (h : Transfers hX l i j) (s : Half) (n : ℕ) (x : X.obj.V) :
    word X hX l (X.obj.ρ (dp D s i n) x) = X.obj.ρ (dp D s j n) (word X hX l x) := by
  have e := LinearMap.congr_fun (h s n) (word X hX l x)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at e
  exact e

theorem opposite (h : Transfers hX l i j) (s : Half) (n : ℕ) (x : X.obj.V) :
    word X hX (j :: l) (X.obj.ρ (dp D s i n) x) =
      X.obj.ρ (reflectedDP D j s j n) (word X hX (j :: l) x) := by
  rw [word_cons, LinearEquiv.trans_apply, h.apply, equiv_apply, dp_apply j hX]
  rfl

/-- Move a reflection across a word transporting its divided powers. -/
theorem move (h : Transfers hX l i j) (hcoord : ∀ a, degree D l a j = a i)
    (hq : D.param i = D.param j) :
    word X hX (l ++ [i]) = word X hX (j :: l) := by
  apply LinearEquiv.toLinearMap_injective
  apply X.p.basis.ext
  intro r
  let a := X.p.degree r
  let x := X.p.basis r
  have hx : X.p.proj a x = x := by simp [a,x]
  have hy : X.p.proj (degree D l a) (word X hX l x) = word X hX l x := by
    rw [word_proj, hx]
  rw [word_append]
  change word X hX l (operator X i x) = operator X j (word X hX l x)
  rw [operator_sum (hX _ _ hx) i .pos (le_max_left _ (cap X j)), map_sum,
    operator_sum (hX _ _ hy) j .pos (le_max_right (cap X i) _), hcoord, hq]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, block.eq_def, block.eq_def]
  split
  · dsimp only
    rw [h.apply, h.apply]
  · rw [map_zero]

end Transfers
end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
