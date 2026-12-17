/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:39:42 +08:00
-/
module

public import CatLib.Modular.WZW.BasicForm

/-! # The Cartan test for WZW comarks

The proposed coefficients of the highest coroot must define a dominant
element of the coroot lattice of squared norm two. We check both properties
by integral arithmetic using the original Cartan matrix (root on the row).
-/

@[expose] public section
namespace CatLib.WZW.DynkinType

/-- Values of the finite simple roots on the vector of comarks. -/
def comarkPairing (t : DynkinType) (i : Fin t.rank) : ℤ :=
  ∑ j, t.cartan i j * t.comark j

private theorem pairA (n : ℕ) (h : 1 ≤ n) (i : Fin n) :
    (A n h).comarkPairing i =
      (if i = ⟨0, h⟩ then 1 else 0) + (if i = ⟨n-1, by omega⟩ then 1 else 0) := by
  have e (j : Fin n) : CartanMatrix.A n i j =
      entry (i.val+1) 2 j - entry i.val 1 j - entry (i.val+2) 1 j := by
    simp only [CartanMatrix.A, Matrix.of_apply, entry]
    grind
  change (∑ j : Fin n, CartanMatrix.A n i j * (1 : ℤ)) = _
  simp only [mul_one, e, Finset.sum_sub_distrib, sum_entry, Fin.ext_iff]
  split_ifs <;> omega

private theorem pairB (n : ℕ) (h : 2 ≤ n) (i : Fin n) :
    (B n h).comarkPairing i = if i = ⟨1, h⟩ then 1 else 0 := by
  let u (x : ℕ) : ℤ := if x = 1 ∨ x = n then 1 else 2
  have eu (j : Fin n) : ((B n h).comark j : ℤ) = u (j.val+1) := by
    simp [u, comark]
  have e (j : Fin n) : CartanMatrix.B n i j * u (j.val+1) =
      entry (i.val+1) (2 * u (i.val+1)) j - entry i.val (u i.val) j -
      entry (i.val+2) ((if i.val+2 = n then 2 else 1) * u (i.val+2)) j := by
    generalize u = f
    simp only [CartanMatrix.B, Matrix.of_apply, entry]
    grind
  change (∑ j : Fin n, CartanMatrix.B n i j * ((B n h).comark j : ℤ)) = _
  simp only [eu, e, Finset.sum_sub_distrib, sum_entry, Fin.ext_iff]
  split_ifs <;> try omega
  all_goals simp only [u]; split_ifs <;> omega

private theorem pairC (n : ℕ) (h : 2 ≤ n) (i : Fin n) :
    (C n h).comarkPairing i = if i = ⟨0, by omega⟩ then 1 else 0 := by
  have e (j : Fin n) : CartanMatrix.C n i j =
      entry (i.val+1) 2 j - entry i.val (if i.val+1 = n then 2 else 1) j -
      entry (i.val+2) 1 j := by
    simp only [CartanMatrix.C, Matrix.of_apply, entry]
    grind
  change (∑ j : Fin n, CartanMatrix.C n i j * (1 : ℤ)) = _
  simp only [mul_one, e, Finset.sum_sub_distrib, sum_entry, Fin.ext_iff]
  split_ifs <;> omega

private theorem pairD (n : ℕ) (h : 4 ≤ n) (i : Fin n) :
    (D n h).comarkPairing i = if i = ⟨1, by omega⟩ then 1 else 0 := by
  let u (x : ℕ) : ℤ := if x = 1 ∨ n ≤ x+1 then 1 else 2
  have eu (j : Fin n) : ((D n h).comark j : ℤ) = u (j.val+1) := by
    simp [u, comark]
  have e (j : Fin n) : CartanMatrix.D n i j * u (j.val+1) =
      entry (i.val+1) (2 * u (i.val+1)) j -
      entry (if i.val+1 = n then n-2 else i.val)
        (u (if i.val+1 = n then n-2 else i.val)) j -
      entry (i.val+2) (if i.val+3 ≤ n then u (i.val+2) else 0) j -
      entry (i.val+3) (if i.val+3 = n then u (i.val+3) else 0) j := by
    generalize u = f
    simp only [CartanMatrix.D, Matrix.of_apply, entry]
    grind (splits := 14)
  change (∑ j : Fin n, CartanMatrix.D n i j * ((D n h).comark j : ℤ)) = _
  simp only [eu, e, Finset.sum_sub_distrib, sum_entry, Fin.ext_iff]
  split_ifs <;> try omega
  all_goals simp only [u]; split_ifs <;> omega

theorem comarkPairing_nonneg (t : DynkinType) : ∀ i, 0 ≤ t.comarkPairing i := by
  cases t with
  | A n h => intro i; rw [pairA]; split_ifs <;> decide
  | B n h => intro i; rw [pairB]; split <;> decide
  | C n h => intro i; rw [pairC]; split <;> decide
  | D n h => intro i; rw [pairD]; split <;> decide
  | _ => decide

theorem comark_norm (t : DynkinType) :
    ∑ i, (t.comark i : ℤ) * (t.corootScale i : ℤ) * t.comarkPairing i = 2 := by
  cases t with
  | A n h =>
    simp [pairA, mul_add, Finset.sum_add_distrib, comark, corootScale, d, lacing]
  | B n h =>
    simp only [pairB, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp [comark, corootScale, d, lacing]
    split <;> decide
  | C n h =>
    simp [pairC, comark, corootScale, d, lacing, show 1 ≠ n by omega]
  | D n h =>
    simp [pairD, comark, corootScale, d, lacing, show ¬ n ≤ 3 by omega]
  | _ => decide

end CatLib.WZW.DynkinType
