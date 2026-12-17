/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:22:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorPermutation

/-! # Independent endomorphisms of the slots of a tensor power

The endomorphism at position zero acts on the rightmost factor.
Permutation of slots transports the diagonal action by precomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorPermutation
open CategoryTheory MonoidalCategory BraidedCategory Equiv InvolutiveCrossing AlternatingPower
open AdjacentRelations
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X : C} {n : ℕ}

/-- Act independently on the n copies of X. -/
def diagonal (X : C) : ∀ n, (Fin n → (X ⟶ X)) → (obj X n ⟶ obj X n)
  | 0, _ => 𝟙 _
  | n+1, f => diagonal X n (fun i => f i.succ) ⊗ₘ f 0

omit [SymmetricCategory C] in
theorem diagonal_comp (f g : Fin n → (X ⟶ X)) :
    diagonal X n f ≫ diagonal X n g = diagonal X n (fun i => f i ≫ g i) := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih => rw [diagonal, diagonal, diagonal, tensorHom_comp_tensorHom, ih]

private theorem rightSwap_diagonal {A : C} (u : A ⟶ A) (f g : X ⟶ X) :
    rightSwap X A ≫ ((u ⊗ₘ f) ⊗ₘ g) = ((u ⊗ₘ g) ⊗ₘ f) ≫ rightSwap X A := by
  rw [rightSwap, associator_naturality_assoc, Category.assoc, Category.assoc,
    ← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_comp_whiskerLeft_assoc, braiding_naturality]

private theorem head_transposition (n : ℕ) :
    transposition (n+2) 0 = swap 0 (Fin.succ (0 : Fin (n+1))) := by
  rw [transposition, dite_eq_left (by omega)]
  rfl

private theorem tail_transposition (n i : ℕ) (hi : i+1 < n) :
    transposition (n+1) (i+1) 0 = 0 ∧
    ∀ j : Fin n, transposition (n+1) (i+1) j.succ = (transposition n i j).succ := by
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+1,hi⟩
  rw [transposition, dite_eq_left (by omega)]
  change swap a.succ b.succ 0 = 0 ∧
    ∀ j : Fin n, swap a.succ b.succ j.succ = (transposition n i j).succ
  constructor
  · exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  intro j
  rw [transposition, dite_eq_left hi]
  change swap a.succ b.succ j.succ = (swap a b j).succ
  simp [swap_apply_def, apply_ite Fin.succ]

theorem adjacent_diagonal (n i : ℕ) (hi : i+1 < n) (f : Fin n → (X ⟶ X)) :
    (tensorCrossing X).adjacent (𝟙_ C) n i ≫ diagonal X n f =
      diagonal X n (f ∘ transposition n i) ≫ (tensorCrossing X).adjacent (𝟙_ C) n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [head_transposition]
        simp only [diagonal, Function.comp_apply, swap_apply_right, swap_apply_left]
        exact rightSwap_diagonal _ _ _
    | succ i =>
      obtain ⟨z,p⟩ := tail_transposition n i (by omega)
      simp only [diagonal, Function.comp_apply, z, p]
      change (tensorCrossing X).adjacent _ n i ▷ X ≫ (_ ⊗ₘ _) =
        (_ ⊗ₘ _) ≫ (tensorCrossing X).adjacent _ n i ▷ X
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, ih i (by omega)]
      rfl

theorem permutation_diagonal (σ : Perm (Fin n)) (f : Fin n → (X ⟶ X)) :
    (permutation X n σ).asHom ≫ diagonal X n f =
      diagonal X n (f ∘ σ) ≫ (permutation X n σ).asHom := by
  have mem : σ ∈ generated n (transposition n) := by rw [generated_transposition]; trivial
  induction mem using Submonoid.closure_induction_left generalizing f with
  | one => simp
  | mul_left a ha b _ ih =>
    obtain ⟨i,hi,rfl⟩ := ha
    rw [map_mul, End.mul_asHom, Category.assoc]
    have e : (permutation X n (transposition n i)).asHom =
        (tensorCrossing X).adjacent (𝟙_ C) n i :=
      (tensorCrossing X).permutationAction_adjacent _ _ _ hi
    rw [e, adjacent_diagonal _ _ hi, ← Category.assoc, ih, Category.assoc]
    rfl

variable [Preadditive C] [MonoidalPreadditive C]

omit [SymmetricCategory C] in
theorem diagonal_zero (f : Fin n → (X ⟶ X)) (j : Fin n) (h : f j = 0) :
    diagonal X n f = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [diagonal]
    cases j using Fin.cases with
    | zero => rw [h]; simp
    | succ j => rw [ih _ j h]; simp

end CatLib.TensorPermutation
