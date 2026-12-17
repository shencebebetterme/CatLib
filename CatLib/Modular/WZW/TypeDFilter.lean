/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:34:38 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDRegion

/-! # Stability of the type D column bounds

The integer coset and all three dominance tests pass from the top of
a simple to its weights and to the lower terms of its Weyl expansion.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => D n hn
local notation "K" => column hn hk

def residue {n : ℕ} (m : ℕ) (f : (Fin n → ℤ) →+ ℤ) :
    (Fin n → ℤ) →+ ZMod m where
  toFun d := (f d : ZMod m)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem first_grading (i : Fin n) : residue 2 (first n) ((T).cartan i) = 0 := by
  change (first n ((T).cartan i) : ZMod 2) = 0
  rw [first_cartan hn]
  split <;> decide

theorem boxes_grading (s : Bool) (i : Fin n) : residue 4 (boxes n s) ((T).cartan i) = 0 := by
  change (boxes n s ((T).cartan i) : ZMod 4) = 0
  rw [boxes_cartan hn]
  split <;> decide

theorem first_dominant (i : Fin n) : 0 ≤ first n ((T).cartan i) := by
  rw [first_cartan hn]
  split <;> omega

theorem boxes_dominant (s : Bool) (i : Fin n) : 0 ≤ boxes n s ((T).cartan i) := by
  rw [boxes_cartan hn]
  split <;> omega

theorem region_basis (a : Weight (T) k) {r : ℕ} (ha : Region r a.degree)
    (i : a.alcoveModule.Index) : Region r (a.alcoveModule.p.degree i) := by
  refine ⟨(a.basis_bound (t := T) (first n) (first_dominant hn) i).trans ha.1,
    (a.basis_grading (t := T) (residue 2 (first n)) (first_grading hn) i).trans ha.2.1,fun s => ?_⟩
  exact (a.basis_bound (t := T) (boxes n s) (boxes_dominant hn s) i).trans (ha.2.2 s)

theorem region_coeff (a b : Weight (T) k) {r : ℕ} (ha : Region r a.degree)
    (h : a.characterCoefficient b ≠ 0) : Region r b.degree := by
  have g : residue 2 (first n) a.degree = residue 2 (first n) b.degree :=
    Classical.byContradiction fun he =>
      h (a.characterCoefficient_grading (t := T) (residue 2 (first n)) (first_grading hn) b he)
  refine ⟨(a.characterCoefficient_bound (t := T) (first n) (first_dominant hn) b h).trans ha.1,
    g.symm.trans ha.2.1,fun s => ?_⟩
  exact (a.characterCoefficient_bound (t := T) (boxes n s) (boxes_dominant hn s) b h).trans (ha.2.2 s)

theorem boxes_residue_column (s : Bool) (r : ℕ) (hr : r ≤ n) (u : Bool) :
    residue 4 (boxes n s) ((K) r u).degree = 2 * (r : ZMod 4) := by
  change (boxes n s ((K) r u).degree : ZMod 4) = _
  rw [boxes_column hn hk s r hr u]
  split <;> push_cast <;> norm_num
  decide

theorem lower_column {r : ℕ} (hr : r ≤ n) (s : Bool) (b : Weight (T) k)
    (hne : b ≠ (K) r s) (h : ((K) r s).characterCoefficient b ≠ 0) :
    ∃ i : Fin (r-1), b = exterior hn hk i.val := by
  have hc := region_coeff hn _ _ (column_region hn hk r hr s) h
  obtain ⟨m,hm,hle,u,rfl⟩ := region_column hn hk r _ hc
  have lt : m < r := by
    by_contra! ge
    have e := le_antisymm hle ge
    subst m
    rcases hr.eq_or_lt with e|e
    · subst r
      have ne : u ≠ s := by rintro rfl; exact hne rfl
      have ht := ((K) n s).characterCoefficient_bound (t := T) (boxes n u) (boxes_dominant hn u) _ h
      rw [boxes_column hn hk u n le_rfl,boxes_column hn hk u n le_rfl,
        ite_eq_right (by simp),ite_eq_left ⟨rfl,ne⟩] at ht
      omega
    · exact hne (by rw [column_lt hn hk e,column_lt hn hk e])
  have lt' : m < r-1 := by
    by_contra! ge
    have e : r = m + 1 := by omega
    apply h
    apply Weight.characterCoefficient_grading (t := T) (residue 4 (boxes n s)) (boxes_grading hn s)
    rw [boxes_residue_column hn hk s r hr,boxes_residue_column hn hk s m hm,e,
      Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact fun eq => (by decide : (2 : ZMod 4) ≠ 0) (add_eq_left.mp eq)
  exact ⟨⟨m,lt'⟩,column_lt hn hk (lt.trans_le hr) u⟩

end CatLib.WZW.TypeD
