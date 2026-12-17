/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:04:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralMinor
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Matrix entries and orbits of pairs of words

The commutant of the product of the symmetric groups consists of matrices
constant on simultaneous orbits. Two pairs are in the same orbit when their
monomials in the entries of generic matrices agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset Equiv MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] {d n : I → ℕ} {K : Type*} [Field K]

def move (b : Words d n) (σ : Perms n) : Words d n := fun i => b i ∘ σ i

theorem tensorOp_apply (σ : Perms n) (b c : Words d n) :
    tensorOp K d σ b c = if move b σ = c then 1 else 0 := by
  simp only [tensorOp, Matrix.of_apply, op_apply, Fintype.prod_boole, funext_iff, move]

theorem left_move (σ : Perms n) (A : Matrix (Words d n) (Words d n) K)
    (b c : Words d n) : (tensorOp K d σ * A) b c = A (move b σ) c := by
  simp [Matrix.mul_apply, tensorOp_apply]

theorem right_move (σ : Perms n) (A : Matrix (Words d n) (Words d n) K)
    (b c : Words d n) : (A * tensorOp K d σ) b (move c σ) = A b c := by
  have he (a : Words d n) : move a σ = move c σ ↔ a = c := by
    refine ⟨fun h => funext fun i => ?_, fun h => by rw [h]⟩
    exact Function.Surjective.injective_comp_right (σ i).surjective (congrFun h i)
  simp [Matrix.mul_apply, tensorOp_apply, he]

def action (K : Type*) [Field K] (d n : I → ℕ) :
    Perms n →* Matrix (Words d n) (Words d n) K where
  toFun := tensorOp K d
  map_one' := by
    ext b c
    rw [tensorOp_apply, Matrix.one_apply]
    rfl
  map_mul' σ τ := by
    ext b c
    rw [left_move, tensorOp_apply, tensorOp_apply]
    rfl

abbrev Slot (d : I → ℕ) := Σ i, Fin (d i) × Fin (d i)

def histogram (z : Words d n × Words d n) : Slot d →₀ ℕ :=
  ∑ i, ∑ j, Finsupp.single ⟨i, z.1 i j, z.2 i j⟩ 1

theorem histogram_apply (b c : Words d n) (i : I) (t : Fin (d i) × Fin (d i)) :
    histogram (b, c) ⟨i, t⟩ = Fintype.card {j // (b i j, c i j) = t} := by
  rw [histogram, Finsupp.finsetSum_apply, Fintype.sum_eq_single i]
  · simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]
  · intro l hl
    rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne
      (fun he => hl (congrArg Sigma.fst he).symm)

theorem same_orbit {b c b' c' : Words d n}
    (h : histogram (b, c) = histogram (b', c')) :
    ∃ σ : Perms n, b = move b' σ ∧ c = move c' σ := by
  have hσ (i : I) : ∃ σ : Perm (Fin (n i)), ∀ j,
      (b i j, c i j) = (b' i (σ j), c' i (σ j)) := by
    let e (t : Fin (d i) × Fin (d i)) :
        {j // (b i j, c i j) = t} ≃ {j // (b' i j, c' i j) = t} :=
      Fintype.equivOfCardEq (by rw [← histogram_apply, ← histogram_apply, h])
    exact ⟨Equiv.ofFiberEquiv e, fun j => (Equiv.ofFiberEquiv_map e j).symm⟩
  choose σ hσ' using hσ
  exact ⟨σ, funext fun i => funext fun j => congrArg Prod.fst (hσ' i j),
    funext fun i => funext fun j => congrArg Prod.snd (hσ' i j)⟩

/-- Extract any desired orbit-constant matrix by a single linear functional
on the polynomial entries of the generic tensor power. -/
theorem orbit_functional (B : Matrix (Words d n) (Words d n) K)
    (h : ∀ σ, tensorOp K d σ * B = B * tensorOp K d σ) :
    ∃ L : MvPolynomial (Slot d) K →ₗ[K] K,
      ∀ b c, L (monomial (histogram (b, c)) 1) = B b c := by
  have hf : Function.FactorsThrough (fun z : Words d n × Words d n => B z.1 z.2) histogram := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ he
    obtain ⟨σ, rfl, rfl⟩ := same_orbit he
    exact (left_move σ B b' (move c' σ)).symm.trans
      ((congrArg (fun A => A b' (move c' σ)) (h σ)).trans (right_move σ B b' c'))
  let f := Function.extend histogram (fun z : Words d n × Words d n => B z.1 z.2) 0
  refine ⟨(basisMonomials (Slot d) K).constr K f, fun b c => ?_⟩
  rw [show (monomial (histogram (b, c)) 1 : MvPolynomial (Slot d) K) =
        basisMonomials _ _ (histogram (b, c)) by rw [coe_basisMonomials], Module.Basis.constr_basis]
  exact hf.extend_apply 0 (b, c)

end CatLib.Frobenius.PlacePermutation
