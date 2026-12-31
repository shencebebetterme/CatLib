/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:43:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ConstantTraces

/-! # Four matrices span the words in two matrices of size two
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace Binary
variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
abbrev Pair (R : Type) := Matrix (Fin 2) (Fin 2) R

theorem square (X : Pair K) : X*X = X.trace • X - X.det • (1 : Pair K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,Matrix.trace_fin_two] <;> ring

theorem reverse (X Y : Pair K) :
    Y*X = Y.trace • X + X.trace • Y +
      ((X*Y).trace - X.trace*Y.trace) • (1 : Pair K) - X*Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two] <;> ring

theorem triple (X Y : Pair K) :
    Y*(X*Y) = (X*Y).trace • Y + Y.det • X - (Y.det * X.trace) • (1 : Pair K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,Matrix.trace_fin_two] <;> ring

variable {X Y : Pair K} {F : Subfield K}

/-- The field of coefficients needs just the two determinants and
the three traces. Neither diagonalizability nor simplicity is required. -/
theorem stable (x : X.trace ∈ F) (y : Y.trace ∈ F) (xy : (X*Y).trace ∈ F)
    (a : X.det ∈ F) (b : Y.det ∈ F) :
    let S := Submodule.span F ({1,X,Y,X*Y} : Set (Pair K))
    ∀ z ∈ S, X*z ∈ S ∧ Y*z ∈ S := by
  intro S
  have t : (1 : Pair K) ∈ S := Submodule.subset_span (by simp)
  have p : X ∈ S := Submodule.subset_span (by simp)
  have q : Y ∈ S := Submodule.subset_span (by simp)
  have r : X*Y ∈ S := Submodule.subset_span (by simp)
  have l {u : K} (v : u ∈ F) {M : Pair K} (m : M ∈ S) : u • M ∈ S :=
    S.smul_mem ⟨u,v⟩ m
  intro z h
  induction h using Submodule.span_induction with
  | mem w hw =>
    simp only [mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · rw [mul_one,mul_one]; exact ⟨p,q⟩
    · rw [square,reverse]
      exact ⟨S.sub_mem (l x p) (l a t),
        S.sub_mem (S.add_mem (S.add_mem (l y p) (l x q))
          (l (sub_mem xy (mul_mem x y)) t)) r⟩
    · rw [square]
      exact ⟨r,S.sub_mem (l y q) (l b t)⟩
    rw [← mul_assoc X,square,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,triple]
    exact ⟨S.sub_mem (l x r) (l a q),S.sub_mem (S.add_mem (l xy q) (l b p))
      (l (mul_mem b x) t)⟩
  | zero => simp
  | add _ _ _ _ i j =>
    rw [mul_add,mul_add]
    exact ⟨S.add_mem i.1 j.1,S.add_mem i.2 j.2⟩
  | smul u _ _ i =>
    rw [mul_smul_comm,mul_smul_comm]
    exact ⟨S.smul_mem u i.1,S.smul_mem u i.2⟩

end Binary

end CatLib.Frobenius.Deformation
