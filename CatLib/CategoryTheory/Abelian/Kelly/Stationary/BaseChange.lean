/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:19:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Stationary.Sequences


/-! # Scalar extension of the stationary sequence algebra

A finite sum of pure tensors has a common cutoff. Expanding the first
factor at that cutoff recovers the tensor from its values and works over
any commutative base ring, without flatness.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Stationary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open scoped TensorProduct
variable (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R]

def changeScalars : Seq k k →ₐ[k] Seq k R where
  toFun a := ⟨fun i => algebraMap k R (eval k k i a),by
    obtain ⟨N,h⟩ := stable a
    exact ⟨N,fun i hi => congrArg (algebraMap k R) (h i hi)⟩⟩
  map_one' := ext fun i => map_one (algebraMap k R)
  map_zero' := ext fun i => map_zero (algebraMap k R)
  map_add' a b := ext fun i => map_add (algebraMap k R) (eval k k i a) (eval k k i b)
  map_mul' a b := ext fun i => map_mul (algebraMap k R) (eval k k i a) (eval k k i b)
  commutes' a := ext fun i => rfl

def compare : (Seq k k ⊗[k] R) →ₐ[k] Seq k R :=
  Algebra.TensorProduct.lift (changeScalars k R) (const k R) (fun _ _ => mul_comm _ _)

theorem compare_tmul (a : Seq k k) (b : R) (i : ℕ) :
    eval k R i (compare k R (a ⊗ₜ[k] b)) = (eval k k i a) • b :=
  (Algebra.smul_def _ _).symm

theorem reconstruct (z : Seq k k ⊗[k] R) :
    ∃ m, ∀ N ≥ m,
      ∑ j : Fin (N+1), piece k k N j ⊗ₜ[k] eval k R j (compare k R z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨m,u⟩ := stable a
    refine ⟨m,fun N hN => ?_⟩
    conv_rhs => rw [← expand k k (u.mono hN),TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [compare_tmul,← TensorProduct.smul_tmul,Algebra.smul_def,mul_comm]
    rfl
  | add a b ha hb =>
    obtain ⟨m,u⟩ := ha
    obtain ⟨n,v⟩ := hb
    refine ⟨max m n,fun N hN => ?_⟩
    simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,
      u N ((le_max_left _ _).trans hN),v N ((le_max_right _ _).trans hN)]

theorem injective : Function.Injective (compare k R) := by
  intro a b h
  obtain ⟨m,u⟩ := reconstruct k R a
  obtain ⟨n,v⟩ := reconstruct k R b
  exact (u _ (le_max_left m n)).symm.trans (by rw [h]; exact v _ (le_max_right _ _))

theorem surjective : Function.Surjective (compare k R) := by
  intro a
  obtain ⟨N,h⟩ := stable a
  refine ⟨∑ j : Fin (N+1), piece k k N j ⊗ₜ[k] eval k R j a,ext fun i => ?_⟩
  simp only [map_sum,compare_tmul,eval_piece,ite_smul,one_smul,zero_smul]
  rw [Finset.sum_ite_eq' _ (index N i),ite_eq_left (Finset.mem_univ _),h.index_eq]

/-- Ordinary tensor product with the stationary sequence algebra. -/
def baseChange : Seq k k ⊗[k] R ≃ₐ[k] Seq k R :=
  AlgEquiv.ofBijective (compare k R) ⟨injective k R,surjective k R⟩

end CatLib.Kelly.Stationary
