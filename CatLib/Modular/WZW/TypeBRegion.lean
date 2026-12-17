/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:46:35 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBCoweight

/-! # The column region in the type B weight lattice

Dominant weights with integer first coordinate at most one are exactly
the columns. The sum bound limits the number of boxes in the column.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => B n hn
local notation "E" => exterior hn hk

def Region (r : ℕ) (d : Fin n → ℤ) : Prop :=
  first n d ≤ 2 ∧ (first n d : ZMod 2) = 0 ∧ boxes n d ≤ 2*(r : ℤ)

theorem exterior_region (r : ℕ) (hr : r ≤ n) : Region r ((E) r).degree := by
  rw [Region,first_exterior hn hk r hr,boxes_exterior hn hk r hr]
  exact ⟨by split <;> omega,by split <;> decide,le_rfl⟩

theorem first_pos (i : Fin n) : 1 ≤ firstEntry i := by unfold firstEntry; split <;> omega

include hn in
theorem region_label (r : ℕ) (a : Fin n → ℕ) (h : Region r (fun i => (a i : ℤ))) :
    ∃ m : ℕ, m ≤ n ∧ m ≤ r ∧ a = exteriorLabel m := by
  let d := fun i => (a i : ℤ)
  by_cases hz : ∀ i, a i = 0
  · exact ⟨0,Nat.zero_le _,Nat.zero_le _,by ext i; simp [hz,exteriorLabel]⟩
  obtain ⟨i,hi⟩ := not_forall.mp hz
  have nonneg (i : Fin n) : 0 ≤ firstEntry i * d i :=
    mul_nonneg (by have := first_pos i; omega) (Int.natCast_nonneg _)
  have other (j : Fin n) (hj : j ≠ i) : a j = 0 := by
    have e := sum_le_sum_of_subset_of_nonneg (f := fun u => firstEntry u * d u)
      (subset_univ ({j,i} : Finset (Fin n))) (fun u _ _ => nonneg u)
    rw [sum_pair hj] at e
    have le := e.trans h.1
    simp only [firstEntry,d] at le
    split_ifs at le <;> omega
  have e : d = Pi.single i (a i : ℤ) := by
    ext j
    by_cases hj : j = i
    · simp [d,hj]
    · simp [d,hj,other j hj]
  have he : first n d = firstEntry i * (a i : ℤ) := by
    rw [e]
    simp [first,row,Pi.single_apply]
  have b : first n d ≠ 1 := by
    intro hh
    have g : (first n d : ZMod 2) = 0 := h.2.1
    rw [hh] at g
    norm_num at g
  have eq : firstEntry i * (a i : ℤ) = 2 := by
    have hp : 0 < firstEntry i * (a i : ℤ) :=
      mul_pos (first_pos _) (by omega)
    have hle : first n d ≤ 2 := h.1
    omega
  have ea : a = exteriorLabel (i.val+1) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [firstEntry,exteriorLabel] at eq ⊢
      split_ifs at * <;> omega
    · simp [other j hj,exteriorLabel,show j.val ≠ i.val from fun h => hj (Fin.ext h)]
  refine ⟨i.val+1,i.isLt,?_,ea⟩
  have hb := h.2.2
  rw [ea] at hb
  change boxes n (exterior hn (k := 2) le_rfl (i.val+1)).degree ≤ _ at hb
  rw [boxes_exterior hn le_rfl _ i.isLt] at hb
  omega

theorem region_exterior (r : ℕ) (a : Weight (T) k) (ha : Region r a.degree) :
    ∃ m : ℕ, m ≤ n ∧ m ≤ r ∧ a = (E) m := by
  obtain ⟨m,hm,le,e⟩ := region_label hn r a.val ha
  exact ⟨m,hm,le,Subtype.ext e⟩

theorem region_basis (a : Weight (T) k) {r : ℕ} (ha : Region r a.degree)
    (i : a.alcoveModule.Index) : Region r (a.alcoveModule.p.degree i) :=
  ⟨(a.basis_bound (t := T) (first n) (first_dominant hn) i).trans ha.1,
    (a.basis_grading (t := T) (residue n) (first_grading hn) i).trans ha.2.1,
    (a.basis_bound (t := T) (boxes n) (boxes_dominant hn) i).trans ha.2.2⟩

theorem region_coeff (a b : Weight (T) k) {r : ℕ} (ha : Region r a.degree)
    (h : a.characterCoefficient b ≠ 0) : Region r b.degree := by
  have g : residue n a.degree = residue n b.degree :=
    Classical.byContradiction fun he =>
      h (a.characterCoefficient_grading (t := T) (residue n) (first_grading hn) b he)
  exact ⟨(a.characterCoefficient_bound (t := T) (first n) (first_dominant hn) b h).trans ha.1,
    g.symm.trans ha.2.1,
    (a.characterCoefficient_bound (t := T) (boxes n) (boxes_dominant hn) b h).trans ha.2.2⟩

end CatLib.WZW.TypeB
