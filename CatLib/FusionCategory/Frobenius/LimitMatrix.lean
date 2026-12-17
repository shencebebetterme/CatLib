/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:32:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Specializes
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Matrix limits and the tree-to-lattice comparison

A bounded family of invertible matrices with bounded inverses gives
an actual invertible matrix over the limit field. Finite-dimensional
matrix products commute with specialization, and eventual integrality
survives the change of field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter Matrix
open scoped NNReal Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k ι I J K : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}

theorem Specializes.prod {a : ι → J → k} {b : J → FieldLimit U w}
    (s : Finset J) (h : ∀ j ∈ s, Specializes U w (fun i => a i j) (b j)) :
    Specializes U w (fun i => ∏ j ∈ s, a i j) (∏ j ∈ s, b j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (U := U) (w := w))
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h _ (Finset.mem_insert_of_mem hl))

theorem Specializes.le {f : ι → k} {x : FieldLimit U w} (h : Specializes U w f x)
    (hw : IsNonarchimedean w) {C : ℝ≥0} (he : ∀ᶠ i in U, w (f i) ≤ C) :
    absolute U hw x ≤ C :=
  le_of_tendsto (Specializes.tendsto U hw h) he

def MatrixLimit (U : Ultrafilter ι) (w : AbsoluteValue k ℝ≥0) (f : ι → Matrix I J k)
    (A : Matrix I J (FieldLimit U w)) := ∀ i j, Specializes U w (fun n => f n i j) (A i j)

namespace MatrixLimit
variable {f : ι → Matrix I J k} {g : ι → Matrix J K k}
    {A : Matrix I J (FieldLimit U w)} {D : Matrix J K (FieldLimit U w)}

theorem exists_of_bound (h : ∀ i j, ∃ C, ∀ᶠ n in U, w (f n i j) ≤ C) :
    ∃ A, MatrixLimit U w f A := by
  choose x hx using fun i j => Specializes.exists_of_bound (h i j)
  exact ⟨Matrix.of x,hx⟩

theorem unique {B : Matrix I J (FieldLimit U w)} (h : MatrixLimit U w f A)
    (h' : MatrixLimit U w f B) : A = B := Matrix.ext fun i j => (h i j).unique (h' i j)

theorem mul [Fintype J] (h : MatrixLimit U w f A) (h' : MatrixLimit U w g D) :
    MatrixLimit U w (fun n => f n * g n) (A * D) := by
  intro i l
  simp only [Matrix.mul_apply]
  exact Specializes.sum _ fun j _ => (h i j).mul (h' j l)

theorem integral (h : MatrixLimit U w f A) (hw : IsNonarchimedean w)
    (he : ∀ i j, ∀ᶠ n in U, w (f n i j) ≤ 1) :
    ∀ i j, absolute U hw (A i j) ≤ 1 :=
  fun i j => (h i j).le hw (he i j)

theorem one [DecidableEq I] : MatrixLimit U w (fun _ => (1 : Matrix I I k)) 1 := by
  intro i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.one_apply_eq]
    exact Specializes.one
  · simpa only [Matrix.one_apply_ne e] using (Specializes.zero (U := U) (w := w))

theorem invertible [Fintype I] [DecidableEq I] (C : ι → (Matrix I I k)ˣ)
    (h : ∀ i j, ∃ M, ∀ᶠ n in U, w ((C n).val i j) ≤ M)
    (h' : ∀ i j, ∃ M, ∀ᶠ n in U, w ((C n).inv i j) ≤ M) :
    ∃ c : (Matrix I I (FieldLimit U w))ˣ,
      MatrixLimit U w (fun n => (C n).val) c.val ∧
      MatrixLimit U w (fun n => (C n).inv) c.inv := by
  obtain ⟨A,ha⟩ := exists_of_bound (f := fun n => (C n).val) h
  obtain ⟨B,hb⟩ := exists_of_bound (f := fun n => (C n).inv) h'
  have hab : A * B = 1 := (ha.mul hb).unique (by simp only [Units.val_inv]; exact one)
  have hba : B * A = 1 := (hb.mul ha).unique (by simp only [Units.inv_val]; exact one)
  exact ⟨⟨A,B,hab,hba⟩,ha,hb⟩

end MatrixLimit
end CatLib.Frobenius.UltraLimit
