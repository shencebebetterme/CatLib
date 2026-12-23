/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:37:17 +08:00
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Algebra.Pi

/-! # Commutative split semisimple algebras -/

@[expose] public section
namespace CatLib
variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

/-- Split semisimplicity in Wedderburn form, over the given field. -/
def IsSplitSemisimpleAlgebra : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
    Nonempty (A ≃ₐ[k] ∀ i, Matrix (Fin (d i)) (Fin (d i)) k)

namespace IsSplitSemisimpleAlgebra
open Matrix

private theorem size_one {n : ℕ} (p : 0 < n)
    (h : ∀ x y : Matrix (Fin n) (Fin n) k, x * y = y * x) : n = 1 := by
  suffices ∀ i j : Fin n, i = j by
    by_contra ne
    have eq := congrArg Fin.val (this ⟨0,p⟩ ⟨1,by omega⟩)
    contradiction
  intro i j
  by_contra ne
  have e := h (single i i 1) (single i j 1)
  rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ (Ne.symm ne)] at e
  simpa using congrArg (fun m => m i j) e

private def block : Matrix (Fin 1) (Fin 1) k ≃ₐ[k] k where
  toFun x := x 0 0
  invFun x := Matrix.of fun _ _ => x
  left_inv x := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp [Matrix.mul_apply]
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

variable {k A}
theorem functions (s : IsSplitSemisimpleAlgebra k A) (c : ∀ x y : A, x * y = y * x) :
    ∃ n : ℕ, Nonempty (A ≃ₐ[k] (Fin n → k)) := by
  obtain ⟨n,d,p,⟨e⟩⟩ := s
  have h (i : Fin n) : d i = 1 := by
    apply size_one k (p i)
    intro x y
    let f := (Pi.evalAlgHom k (fun j => Matrix (Fin (d j)) (Fin (d j)) k) i).comp e.toAlgHom
    have sur : Function.Surjective f := by
      intro z
      refine ⟨e.symm (Pi.single i z),?_⟩
      change e (e.symm _) i = _
      simp
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    rw [← map_mul, ← map_mul, c]
  have hd : d = fun _ => 1 := funext h
  subst d
  exact ⟨n,⟨e.trans (AlgEquiv.piCongrRight fun _ => block k)⟩⟩

theorem of_functions {n : ℕ} (e : A ≃ₐ[k] (Fin n → k)) : IsSplitSemisimpleAlgebra k A :=
  ⟨n,fun _ => 1,fun _ => Nat.zero_lt_one,
    ⟨e.trans (AlgEquiv.piCongrRight fun _ => (block k).symm)⟩⟩

end IsSplitSemisimpleAlgebra
end CatLib
