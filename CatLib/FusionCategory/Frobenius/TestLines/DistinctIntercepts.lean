/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:26:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.SeparatingCoefficients

/-! # Which hyperplanes may coincide after adding a common parameter
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Finite J]
    {H D : k[X]} {P : Ideal k[X]} {u : J → k[X]}

variable {n : ℕ} {f g : Fin n → k[X]} {z : Fin n → k}
    {a b : Option (Edge n)} {i j : Fin n}

def touches (i : Fin n) : Option (Edge n) → Prop
  | none => True
  | some e => i = e.val.1 ∨ i = e.val.2

def intercept (f : Fin n → k[X]) (z : Fin n → k) (d : Option (Edge n)) : k[X] :=
  C (form z (some d))⁻¹ * form f (some d)

theorem signal {r : ℕ} (m : (f i).coeff r ≠ 0)
    (others : ∀ j, j ≠ i → (f j).coeff r = 0)
    (nz : form z (some a) ≠ 0) : (intercept f z a).coeff r ≠ 0 ↔ touches i a := by
  rw [intercept,coeff_C_mul,mul_ne_zero_iff,and_iff_right (inv_ne_zero nz)]
  rcases a with _|⟨⟨b,d⟩,bd⟩
  · rw [form,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ t => others _ t)]
    exact iff_true_intro m
  change (f b - f d).coeff r ≠ 0 ↔ i = b ∨ i = d
  rw [coeff_sub]
  by_cases h : i = b
  · subst b
    exact iff_of_true (by rw [others _ (Ne.symm bd),sub_zero]; exact m) (.inl rfl)
  by_cases u : i = d
  · subst d
    exact iff_of_true (by rw [others _ bd,zero_sub]; exact neg_ne_zero.mpr m) (.inr rfl)
  simp [h,u,others _ (Ne.symm h),others _ (Ne.symm u)]

theorem Separated.support (s : Separated f) (nz : ∀ a, form z (some a) ≠ 0)
    (e : intercept f z a = intercept f z b) (i) : touches i a ↔ touches i b := by
  obtain ⟨r,m,q⟩ := s i
  rw [← signal m q (nz a),← signal m q (nz b),e]

theorem Separated.sum_diff (s : Separated f) (size : 3 ≤ n)
    (nz : ∀ a, form z (some a) ≠ 0) (e : Edge n) :
    intercept f z none ≠ intercept f z (some e) := by
  have h : ({e.val.1,e.val.2} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_pair e.2,Finset.card_univ,Fintype.card_fin]
    exact size
  obtain ⟨i,_,m⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact fun q => m (by simpa [touches] using (s.support nz q i).mp (by trivial : touches i none))

theorem Separated.edges (s : Separated f) (nz : ∀ a, form z (some a) ≠ 0)
    {e d : Edge n} (t : intercept f z (some d) = intercept f z (some e)) :
    (d.val.1 = e.val.1 ∧ d.val.2 = e.val.2) ∨ (d.val.1 = e.val.2 ∧ d.val.2 = e.val.1) := by
  have a := (s.support nz t d.val.1).mp (.inl rfl)
  have b := (s.support nz t d.val.2).mp (.inr rfl)
  change d.val.1 = _ ∨ d.val.1 = _ at a
  change d.val.2 = _ ∨ d.val.2 = _ at b
  have := d.2
  grind

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
