/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:09:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorPacking
public import CatLib.FusionCategory.Frobenius.TensorBalance

/-! # From mixed multilinear invariants to intertwiners

Write each mixed tensor as a rectangular matrix. Expanding only the row
indices, or only the column indices, identifies the two sides of the
intertwining equation. Expanding both evaluates the invariant.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {K : Type*} [Field K]

omit [Fintype V] in
theorem col_expansion (P : Matrix U U K) (b : U) (c : V) :
    P * Matrix.single b c (1 : K) = ∑ i, P i b • Matrix.single i c (1 : K) := by
  ext i l
  by_cases h : l = c
  · subst l
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_single_apply_same]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Matrix.sum_apply, Ne.symm h]

omit [Fintype U] in
theorem row_expansion (Q : Matrix V V K) (b : U) (c : V) :
    Matrix.single b c (1 : K) * Q = ∑ j, Q c j • Matrix.single b j (1 : K) := by
  ext i l
  by_cases h : i = b
  · subst i
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.single_mul_apply_same]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
    simp [Matrix.sum_apply, Ne.symm h]

theorem entries_expansion (X : Matrix U V K) :
    X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : K) := by
  ext i l
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

end

variable {I J : Type*} [Fintype I] [Fintype J] {d : I → ℕ} {K : Type*} [Field K]
    {p q : J → I → ℕ}

abbrev Mixed (d : I → ℕ) (p q : I → ℕ) (K : Type*) :=
  Matrix (Words d p) (Words d q) K

variable (M : MultilinearMap K (fun j => Mixed d (p j) (q j) K) K)

def coefficients : Mixed d (total q) (total p) K :=
  Matrix.of fun c b => M (fun j =>
    Matrix.single (splitWord d p b j) (splitWord d q c j) 1)

theorem coeff_split (b : Columns d p) (c : Columns d q) :
    coefficients M ((splitWord d q).symm c) ((splitWord d p).symm b) =
      M (fun j => Matrix.single (b j) (c j) 1) := by
  simp [coefficients]

def MixedInvariant : Prop :=
  ∀ g : Matrices d K, (∀ i, (g i).det ≠ 0) →
    ∀ X, M (fun j => tensorPower (p j) g * X j * tensorPower (q j) g⁻¹) = M X

theorem coefficients_intertwine (hi : MixedInvariant M) : Intertwines (coefficients M) := by
  intro g hg
  ext c b
  obtain ⟨b, rfl⟩ := (splitWord d p).symm.surjective b
  obtain ⟨c, rfl⟩ := (splitWord d q).symm.surjective c
  let E (j : J) : Mixed d (p j) (q j) K := Matrix.single (b j) (c j) 1
  have he : M (fun j => tensorPower (p j) g * E j) =
      M (fun j => E j * tensorPower (q j) g) := by
    simpa only [Matrix.mul_assoc, tensorPower_inv _ hg, Matrix.mul_one] using
      hi g hg (fun j => E j * tensorPower (q j) g)
  simp only [E, col_expansion, row_expansion] at he
  rw [M.map_sum (fun j i => tensorPower (p j) g i (b j) • Matrix.single i (c j) (1 : K)),
      M.map_sum (fun j l => tensorPower (q j) g (c j) l • Matrix.single (b j) l (1 : K))] at he
  simp only [M.map_smul_univ, smul_eq_mul] at he
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (splitWord d p).symm,
    ← Equiv.sum_comp (splitWord d q).symm]
  simp only [coeff_split, tensorPower_join]
  simpa only [mul_comm] using he

theorem pair_coefficients (x : ∀ j, Mixed d (p j) (q j) K) :
    pair x (coefficients M) = M x := by
  rw [pair_apply]
  conv_rhs =>
    enter [2]
    change fun j => x j
    ext j
    rw [entries_expansion (x j)]
  rw [M.map_sum (fun j b => ∑ c, x j b c • Matrix.single b c (1 : K))]
  refine sum_congr rfl fun b _ => ?_
  rw [M.map_sum (fun j c => x j (b j) c • Matrix.single (b j) c (1 : K))]
  simp only [M.map_smul_univ, smul_eq_mul, coeff_split]

theorem integral_mixed [CharZero K] {w : AbsoluteValue K ℝ≥0} (hw : IsNonarchimedean w)
    (hi : MixedInvariant M) (x : ∀ j, Mixed d (p j) (q j) K)
    (hm : ∀ (b : Columns d p) (c : Columns d q),
      w (M (fun j => Matrix.single (b j) (c j) 1)) ≤ 1)
    (hx : ∀ h : total q = total p, ∀ σ : Perms (total p),
      w (pair x (h.symm ▸ tensorOp K d σ)) ≤ 1) :
    w (M x) ≤ 1 := by
  rw [← pair_coefficients]
  exact integral_intertwiner hw _ (coefficients_intertwine M hi)
    (fun c b => hm (splitWord d p b) (splitWord d q c)) _ hx

end CatLib.Frobenius.PlacePermutation
