/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:36:28 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Inversion

/-! # A finite test for reality by opposition on the level torus -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k

namespace ScaledForm

def word (t : DynkinType) (w : List (Fin t.rank)) :
    (Fin t.rank → ℤ) →+ (Fin t.rank → ℤ) where
  toFun p := w.foldl (reflect t) p
  map_zero' := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have z : reflect t 0 i = 0 := by ext; simp [reflect]
      rw [List.foldl_cons,z,ih]
  map_add' p q := by
    induction w generalizing p q with
    | nil => rfl
    | cons i w ih =>
      have add : reflect t (p+q) i = reflect t p i + reflect t q i := by
        ext j
        simp only [reflect,Pi.add_apply,add_mul,sum_add_distrib]
        split <;> ring
      rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,add,ih]

theorem negative (w : List (I)) (h : ∀ i j : I,
    w.foldl (reflect t) (Pi.single i 1) j = -(Pi.single i 1 : L) j) (x : L) :
    w.foldl (reflect t) x = -x := by
  have s (i : I) : word t w (Pi.single i 1) = -(Pi.single i 1) := funext (h i)
  change word t w x = -x
  rw [pi_eq_sum_univ' x,map_sum]
  simp only [map_zsmul,s,smul_neg,sum_neg_distrib]

theorem real (A : ScaledForm t d) (w : List (I)) (h : ∀ i j : I,
    w.foldl (reflect t) (Pi.single i 1) j = -(Pi.single i 1 : L) j) :
    eigenvalueField t k ≤ SlTwo.realField (d*κ) := by
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  refine real_mem (Nat.mul_pos A.pos (t.shiftedLevel_pos k))
    ((eigenvalueField_le_iff _).mp A.upper _ _) ?_
  let := a.alcoveFintype
  rw [← A.eval_column]
  conv_rhs => rw [← eval_word _ _ _ w,negative w h]
  unfold evaluate
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,map_zpow₀,zeta_conjugate,zpow_neg,inv_zpow]

end ScaledForm
end CatLib.WZW
