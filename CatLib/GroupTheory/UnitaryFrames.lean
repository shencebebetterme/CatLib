/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:27:01 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryBasis
public import CatLib.GroupTheory.UnitaryFourVectors
public import CatLib.GroupTheory.UnitarySingerMatrix

/-! # Counting unitary matrices by their first column

Over a finite quadratic field the choices of the first column are
the vectors of norm one. The remaining columns form an orthonormal
basis of the orthogonal complement, which is itself isometric to the
standard space in one dimension less.
-/

@[expose] public section
namespace CatLib.Unitary
open Matrix
open scoped Matrix

variable {F : Type*} [Field F] [StarRing F] {n : ℕ}

theorem hermitianProduct_add (x y z : Fin n → F) :
    hermitianProduct x (y + z) = hermitianProduct x y + hermitianProduct x z := by
  simp only [hermitianProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem hermitianProduct_smul (x y : Fin n → F) (a : F) :
    hermitianProduct x (a • y) = a * hermitianProduct x y := by
  simp only [hermitianProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem hermitianProduct_symm (x y : Fin n → F) :
    hermitianProduct y x = star (hermitianProduct x y) := by
  simp only [hermitianProduct, star_sum, star_mul, star_star]

theorem hermitianProduct_nondegenerate (x : Fin n → F)
    (h : ∀ y, hermitianProduct x y = 0) : x = 0 := by
  funext i
  simpa [hermitianProduct, Pi.single_apply] using h (Pi.single i 1)

/-- Ordered orthonormal frames for the standard Hermitian product. -/
abbrev Frame (F : Type*) [Field F] [StarRing F] (n : ℕ) :=
  {v : Fin n → Fin n → F // ∀ i j, hermitianProduct (v i) (v j) = if i = j then 1 else 0}

/-- The columns of a unitary matrix, in their natural order. -/
def unitaryFrameEquiv (F : Type*) [Field F] [StarRing F] (n : ℕ) :
    unitaryGroup (Fin n) F ≃ Frame F n where
  toFun A := ⟨A.valᵀ, fun i j => by
    have h := mem_unitaryGroup_iff'.mp A.property
    simpa only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      hermitianProduct, transpose_apply] using congrArg (fun M => M i j) h⟩
  invFun v := ⟨(Matrix.of v.val)ᵀ, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    simpa only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.of_apply,
      Matrix.one_apply, hermitianProduct] using v.property i j⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def first (v : Frame F (n+1)) : normFiber (n+1) (1 : F) :=
  ⟨v.val 0, by simpa using v.property 0 0⟩

/-- An isometry of a unit vector's complement with the standard space gives
a bijection between frames in that standard space and frames starting at x. -/
private theorem card_first (x : normFiber (n+1) (1 : F))
    (W : Submodule F (Fin (n+1) → F))
    (mem : ∀ v, v ∈ W ↔ hermitianProduct x.val v = 0)
    (e : W ≃ₗ[F] (Fin n → F))
    (iso : ∀ u v : W, hermitianProduct u.val v.val = hermitianProduct (e u) (e v)) :
    Nat.card {v : Frame F (n+1) // first v = x} = Nat.card (Frame F n) := by
  let fiber := {v : Frame F (n+1) // first v = x}
  have fst (v : fiber) : v.val.val 0 = x.val := congrArg Subtype.val v.property
  let t (v : fiber) (i : Fin n) : W := ⟨v.val.val i.succ, by
    rw [mem, ← fst v, v.val.property, ite_eq_right (Fin.succ_ne_zero i).symm]⟩
  let f (v : fiber) : Frame F n := ⟨fun i => e (t v i), fun i j => by
    rw [← iso]
    simp only [t, v.val.property, Fin.succ_inj]⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro u v h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => rw [fst u, fst v]
    | succ i =>
      have he : e (t u i) = e (t v i) := congrFun (congrArg Subtype.val h) i
      exact congrArg Subtype.val (e.injective he)
  · intro y
    let z (i : Fin n) := e.symm (y.val i)
    have right (i : Fin n) : hermitianProduct x.val (z i).val = 0 :=
      (mem _).mp (z i).property
    have left (i : Fin n) : hermitianProduct (z i).val x.val = 0 := by
      rw [hermitianProduct_symm, right, star_zero]
    have pair (i j : Fin n) :
        hermitianProduct (z i).val (z j).val = if i = j then 1 else 0 := by
      rw [iso]
      simp only [z, LinearEquiv.apply_symm_apply, y.property]
    let v : Frame F (n+1) := ⟨Fin.cons x.val (fun i => (z i).val), by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [x.property, right, left, pair, fun j : Fin n => (Fin.succ_ne_zero j).symm]⟩
    refine ⟨⟨v, rfl⟩, Subtype.ext ?_⟩
    funext i
    exact e.apply_symm_apply (y.val i)

/-- Unit-vector recursion for the order of the unitary group in every characteristic. -/
theorem card_unitary_succ [Finite F] {Q : ℕ} (hq : 2 ≤ Q) (card : Nat.card F = Q^2)
    (star_pow : ∀ x : F, star x = x^Q) (n : ℕ) :
    Nat.card (unitaryGroup (Fin (n+1)) F) =
      Nat.card (normFiber (n+1) (1 : F)) * Nat.card (unitaryGroup (Fin n) F) := by
  let := Fintype.ofFinite (normFiber (n+1) (1 : F))
  rw [Nat.card_congr (unitaryFrameEquiv F (n+1)), Nat.card_congr (unitaryFrameEquiv F n),
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (first (F := F) (n := n))), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := normFiber (n+1) (1 : F))]
  refine Finset.sum_const_nat (fun x _ => ?_)
  have dim : Module.finrank F (Fin (n+1) → F) = n+1 := by simp
  obtain ⟨W,mem,size,nd⟩ := exists_complement hermitianProduct hermitianProduct_add
    hermitianProduct_smul hermitianProduct_symm hermitianProduct_nondegenerate dim x.val x.property
  let B (u v : W) := hermitianProduct u.val v.val
  have add (u v w : W) : B u (v + w) = B u v + B u w := hermitianProduct_add _ _ _
  have smul (u v : W) (a : F) : B u (a • v) = a * B u v := hermitianProduct_smul _ _ _
  have herm (u v : W) : B v u = star (B u v) := hermitianProduct_symm _ _
  obtain ⟨b, ortho⟩ := exists_orthonormal_basis hq card star_pow B add smul herm nd size
  exact card_first x W mem b.equivFun (fun u v =>
    pairing_eq_sum_of_orthonormal B add smul herm b ortho u v)

end CatLib.Unitary
