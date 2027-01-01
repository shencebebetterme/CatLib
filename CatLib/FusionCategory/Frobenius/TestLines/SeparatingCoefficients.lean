/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:25:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.HighParameter

/-! # Separating the coordinate polynomials without moving the samples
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

def Separated (f : Fin n → k[X]) : Prop :=
  ∀ i, ∃ r, (f i).coeff r ≠ 0 ∧ ∀ j, j ≠ i → (f j).coeff r = 0

theorem long_enough (f : Fin n → k[X]) :
    ∃ b : ℕ, ∀ i, (f i).natDegree < b :=
  ⟨Finset.univ.sup (fun i => (f i).natDegree) + 1,fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i))⟩

theorem separate (nz : H ≠ 0) (f : Fin n → k[X]) :
    ∃ g : Fin n → k[X], Separated g ∧ ∀ i, H ∣ g i - f i := by
  obtain ⟨b,h⟩ := long_enough f
  let d := H.natDegree
  let m (i : Fin n) := b + (d+1)*i.val
  let g (i) := f i + H * X ^ m i
  have after (i j) (l : i < j) : d + m i < m j := by
    have u := Nat.mul_le_mul_left (d+1) (show i.val+1 ≤ j.val from l)
    rw [Nat.mul_succ] at u
    unfold m
    omega
  have eq (i j) : (g j).coeff (d + m i) = (H * X ^ m j).coeff (d + m i) := by
    have t : (f j).natDegree < d + m i := lt_of_lt_of_le (h j) (by unfold m; omega)
    unfold g
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt t,zero_add]
  refine ⟨g,fun i => ⟨d + m i,?_,?_⟩,fun i => ⟨_,add_sub_cancel_left _ _⟩⟩
  · rw [eq,coeff_mul_X_pow]
    exact leadingCoeff_ne_zero.mpr nz
  intro j ne
  rw [eq,coeff_mul_X_pow']
  rcases ne.lt_or_gt with t|t
  · have l := after j i t
    rw [ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by change d < _; omega)
  rw [ite_eq_right (after i j t).not_ge]

theorem Separated.injective (s : Separated f) : Injective f := by
  intro i j e
  by_contra t
  obtain ⟨r,m,y⟩ := s i
  exact m (e.symm ▸ y _ (Ne.symm t))

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
