/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5.Columns

/-! # Polarization of the two transported trivalent matrices

The cap projection occupies the first coordinate. The four paths through
vertex 4 start at coordinate 19 in lexicographic order. The other paths
have zero left-associated coefficient.
-/

@[expose] public section
namespace CatLib.MoritaClassification.AlgebraX5.Columns

def entry (j : Fin 25) (i k : Fin 2) : Quad :=
  ![![(column j).t00, (column j).t10], ![(column j).t01, (column j).t11]] i k

def delta (j : Fin 25) (n : ℕ) := Quad.scalar (if j.val = n then denominator else 0)

theorem unit_eq : ∀ i k, unit i k = Quad.scalar (if i = k then denominator else 0) := by
  decide +kernel

theorem columns : ∀ j,
    (rows j).r.add (column j).cap = delta j 0 ∧
    (rows j).s.add (entry j 0 0) = delta j first ∧
    (rows j).t.add ((entry j 0 1).add (entry j 1 0)) =
      (delta j (first+1)).add (delta j (first+2)) ∧
    (rows j).w.add (entry j 1 1) = delta j (first+3) := by
  decide +kernel

noncomputable section

def coeff (x : Quad) : ℂ := x.val / denominator

theorem coeff_add (x y : Quad) : coeff (x.add y) = coeff x + coeff y := by
  rw [coeff, Quad.val_add, add_div]
  rfl

theorem coeff_delta (j : Fin 25) (n : ℕ) :
    coeff (delta j n) = if j.val = n then 1 else 0 := by
  have h : (denominator : ℂ) ≠ 0 := by norm_num [denominator]
  simp [delta, coeff, apply_ite Quad.scalar, apply_ite Quad.val, ite_div, h]

theorem unit_coeff (i k : Fin 2) : coeff (unit i k) = if i = k then 1 else 0 := by
  rw [unit_eq, coeff, Quad.val_scalar]
  split <;> norm_num [denominator]

def left (j : Fin 25) (i k : Fin 2) : ℂ :=
  if j.val = first + 2 * i.val + k.val then 1 else 0

theorem contractions (j : Fin 25) :
    (if j.val = 0 then (1 : ℂ) else 0) - coeff (column j).cap = matrix j 0 ∧
    left j 0 0 - coeff (entry j 0 0) = matrix j 1 ∧
    (left j 0 1 - coeff (entry j 0 1)) + (left j 1 0 - coeff (entry j 1 0)) = matrix j 2 ∧
    left j 1 1 - coeff (entry j 1 1) = matrix j 3 := by
  obtain ⟨a,b,c,d⟩ := columns j
  have h := congrArg coeff a
  have i := congrArg coeff b
  have k := congrArg coeff c
  have l := congrArg coeff d
  simp only [coeff_add, coeff_delta] at h i k l
  refine ⟨(eq_sub_of_add_eq h).symm, (eq_sub_of_add_eq i).symm, ?_, (eq_sub_of_add_eq l).symm⟩
  rw [sub_add_sub_comm]
  exact (eq_sub_of_add_eq k).symm

end
end CatLib.MoritaClassification.AlgebraX5.Columns
