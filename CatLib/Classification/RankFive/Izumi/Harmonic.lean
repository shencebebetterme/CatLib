/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:30:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Rotation

/-! # Lifted involutions of the two-copy core -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Harmonic
open Matrix Coeff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The common symmetry group of all three character blocks. -/
def Symmetry (V : Mat) : Prop := V * Vᵀ = 1 ∧ ∀ n, Preserves V n

theorem symmetry {V : Mat} (orth : V * Vᵀ = 1) (h : Sine V) : Symmetry V :=
  ⟨orth,fun n => (preserves_iff orth n).mpr (Or.inr h)⟩

theorem identity_symmetry : Symmetry 1 := by
  apply symmetry (by simp)
  intro i j k l
  simp [Matrix.one_apply,ite_mul,mul_ite]

theorem quarter_symmetry : Symmetry quarter := by
  apply symmetry
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [quarter,Matrix.mul_apply,Fin.sum_univ_two]
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [quarter,quartic,Fin.sum_univ_two]

/-- The two reflections used to move the coordinate axes to the
diagonals of the square. -/
def reflect (r s : ℂ) : Mat := !![r,s;s,-r]

theorem reflect_symmetry {r s : ℂ} (x : r^2 = 1/2) (y : s^2 = 1/2) :
    Symmetry (reflect r s) := by
  apply symmetry
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflect,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination x+y
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [reflect,quartic,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination 2*x-2*y | linear_combination 2*y-2*x

/-- The four possible lifts become conjugate through orthogonal
changes of basis simultaneously preserving all core blocks. -/
theorem conjugate {U : Mat} (orth : U * Uᵀ = 1) (core : Preserves U 1)
    (sq : ∃ c : ℂ, (U * exchange) ^ 2 = c • (1 : Mat)) :
    ∃ V : Mat, V * Vᵀ = 1 ∧ (∀ n : ℕ, Preserves V n) ∧
       U * exchange * V = V * exchange := by
  obtain ⟨r,h⟩ := IsAlgClosed.exists_pow_nat_eq (1/2 : ℂ) (show 0 < 2 by decide)
  have g : (-r)^2 = 1/2 := by rw [neg_sq,h]
  rcases form orth core sq with e|e|e|e <;> subst U
  · exact ⟨1,identity_symmetry.1,identity_symmetry.2,by simp⟩
  · refine ⟨quarter,quarter_symmetry.1,quarter_symmetry.2,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exchange,quarter,Matrix.mul_apply,Fin.sum_univ_two]
  · have p := reflect_symmetry h h
    refine ⟨reflect r r,p.1,p.2,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflect,exchange,quarter,Matrix.mul_apply,Fin.sum_univ_two]
  · have p := reflect_symmetry h g
    refine ⟨reflect r (-r),p.1,p.2,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflect,exchange,quarter,Matrix.mul_apply,Fin.sum_univ_two]

end CatLib.IzumiXu.Harmonic
