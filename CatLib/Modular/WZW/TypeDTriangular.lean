/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:35:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDFilter

/-! # The two type D exterior character expansions

The bounds for the signed column sums separate the top two characters,
even though their heights agree. Root-lattice parity removes the preceding
column from both expansions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => D n hn
local notation "E" => exterior hn hk
local notation "K" => column hn hk

theorem column_triangular (r : ℕ) (hr : r ≤ n) (s : Bool) :
    ∃ c : Fin (r-1) → ℂ, ∀ b : Weight (T) k, ((K) r s).actualCharacter b =
      (T).character k ((K) r s).val b + ∑ i, c i * (T).character k ((E) i.val).val b := by
  let a := (K) r s
  refine ⟨fun i => a.characterCoefficient ((E) i.val), fun b => ?_⟩
  have e := congrFun (((T).characterBasis k).sum_repr a.actualCharacter) b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, DynkinType.characterBasis_apply] at e
  change a.actualCharacter b = _
  rw [← e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  change a.characterCoefficient a * _ + ∑ c ∈ Finset.univ.erase a, a.characterCoefficient c * _ = _
  rw [a.characterCoefficient_height.1, one_mul]
  congr 1
  symm
  refine sum_of_injOn (fun i : Fin (r-1) => (E) i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ h
    have eq := congrArg (fun z : Weight (T) k => boxes n true z.degree) h
    change boxes n true ((E) i.val).degree = boxes n true ((E) j.val).degree at eq
    rw [boxes_exterior hn hk true _ (by omega),boxes_exterior hn hk true _ (by omega)] at eq
    simp at eq
    exact Fin.ext (by omega)
  · intro i _
    refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
    have eq := congrArg (fun z : Weight (T) k => boxes n s z.degree) h
    change boxes n s ((E) i.val).degree = boxes n s ((K) r s).degree at eq
    rw [boxes_exterior hn hk s _ (by omega),boxes_column hn hk s r hr s] at eq
    simp only [ne_eq,not_true_eq_false,and_false,ite_false] at eq
    split_ifs at eq <;> omega
  · intro c hc hn'
    have hz : a.characterCoefficient c = 0 := by
      by_contra he
      obtain ⟨i,hi⟩ := lower_column hn hk hr s c (ne_of_mem_erase hc) he
      exact hn' ⟨i,mem_univ _,hi.symm⟩
    rw [hz,zero_mul]

theorem exterior_triangular (r : ℕ) (hr : r ≤ n) :
    ∃ c : Fin (r-1) → ℂ, ∀ b : Weight (T) k, ((E) r).actualCharacter b =
      (T).character k ((E) r).val b + ∑ i, c i * (T).character k ((E) i.val).val b := by
  simpa only [column_true] using column_triangular hn hk r hr true

theorem opposite_triangular :
    ∃ c : Fin (n-1) → ℂ, ∀ b : Weight (T) k, (opposite hn hk).actualCharacter b =
      (T).character k (opposite hn hk).val b + ∑ i, c i * (T).character k ((E) i.val).val b := by
  simpa only [column_opposite] using column_triangular hn hk n le_rfl false

end CatLib.WZW.TypeD
