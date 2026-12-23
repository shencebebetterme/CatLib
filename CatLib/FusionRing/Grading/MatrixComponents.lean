/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:25:25 +08:00
-/
module

public import CatLib.FusionRing.Grading.FirstOccurrence

/-! # Indecomposable blocks of multiplication by a nonnegative element -/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib
namespace MatrixComponents

variable {I : Type*} (M : Matrix I I ℤ)

/-- Absence of a nontrivial zero upper-right rectangle, including the
one-by-one zero matrix. A subset here indexes the columns of the rectangle. -/
def Indecomposable :=
  ∀ S : Set I, S.Nonempty → (∀ i j, j ∈ S → M i j ≠ 0 → i ∈ S) → S = Set.univ

variable [Fintype I]

def Linked (i j : I) := ∃ n : ℕ, (M^n) i j ≠ 0

theorem refl (i : I) : Linked M i i := ⟨0, by simp⟩
theorem edge {i j : I} (h : M i j ≠ 0) : Linked M i j := ⟨1, by rwa [pow_one]⟩

theorem stable (S : Set I) (h : ∀ i j, j ∈ S → M i j ≠ 0 → i ∈ S)
    {i j : I} (hj : j ∈ S) (e : Linked M i j) : i ∈ S := by
  obtain ⟨n,hn⟩ := e
  induction n generalizing i with
  | zero =>
    by_cases he : i = j
    · exact he.symm ▸ hj
    · simp [he] at hn
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at hn
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact h i k (ih (right_ne_zero_of_mul hk)) (left_ne_zero_of_mul hk)

variable {M} (pos : ∀ i j, 0 ≤ M i j)
include pos

theorem trans {i j l : I} (e : Linked M i j) (f : Linked M j l) :
    Linked M i l := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := f
  have p (n : ℕ) (r s : I) : 0 ≤ (M^n) r s := by
    induction n generalizing r with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (pos _ _) (ih _)
  refine ⟨a+b, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact (Finset.sum_pos' (fun k _ => mul_nonneg (p a i k) (p b k l))
    ⟨j, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (p _ _ _) ha.symm)
      (lt_of_le_of_ne (p _ _ _) hb.symm)⟩).ne'

theorem indecomposable_iff : Indecomposable M ↔ ∀ i j, Linked M i j := by
  constructor
  · intro h i j
    let S : Set I := {a | Linked M a j}
    have e : S = Set.univ := h S ⟨j,refl M j⟩ (fun _ _ hb ha => trans pos (edge M ha) hb)
    exact show i ∈ S from e.symm ▸ Set.mem_univ i
  · rintro h S ⟨j,hj⟩ hs
    exact Set.eq_univ_of_forall fun i => stable M S hs hj (h i j)

variable (sym : ∀ i j, Linked M i j → Linked M j i)
include sym

def blocks : Setoid I where
  r := Linked M
  iseqv := ⟨refl M, fun {i j} => sym i j, trans pos⟩

theorem block_indecomposable (a : I) :
    Indecomposable (M.submatrix (fun i : {i // Linked M i a} => i.val)
      (fun j : {j // Linked M j a} => j.val)) := by
  rintro S ⟨j,hj⟩ hs
  let T := Subtype.val '' S
  have cl : ∀ i j, j ∈ T → M i j ≠ 0 → i ∈ T := by
    rintro i _ ⟨k,hk,rfl⟩ h
    exact ⟨⟨i,trans pos (edge M h) k.property⟩, hs _ k hk h, rfl⟩
  apply Set.eq_univ_of_forall
  intro i
  obtain ⟨k,hk,e⟩ := stable M T cl (Set.mem_image_of_mem _ hj)
    (trans pos i.property (sym _ _ j.property))
  exact (Subtype.ext e : k = i) ▸ hk

end MatrixComponents


namespace BasedRingData
open MatrixComponents
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    (hu : B.IsUnital) {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
local notation "M" => Algebra.leftMulMatrix B.basis x

include hx in
theorem left_nonneg (i j : I) : 0 ≤ (M) i j := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact B.mul_coords_nonneg hx (B.basis_coords_nonneg j) i

include hu hx

theorem linked_symm (i j : I) (h : Linked (M) i j) : Linked (M) j i := by
  obtain ⟨n,hn⟩ := h
  rw [← map_pow, Algebra.leftMulMatrix_eq_repr_mul] at hn
  obtain ⟨a,b,ha,hb,hc⟩ := B.factor_coord hn
  have e : j = b := by
    by_contra ne
    simp [ne] at hb
  subst b
  obtain ⟨m,hm⟩ := B.dual_reachable hu hx ha
  refine ⟨m,?_⟩
  rw [← map_pow, Algebra.leftMulMatrix_eq_repr_mul]
  exact B.mul_coord_ne_zero (B.pow_coords_nonneg hx m) (B.basis_coords_nonneg i)
    hm (by simp : B.basis.repr (B.basis i) i ≠ 0) ((B.occurs_left_dual a j i).mp hc)

/-- KSZ §5.2 in any unital fusion ring. Entries between distinct blocks
vanish and each restricted matrix is indecomposable. -/
theorem left_blocks :
    ∃ s : Setoid I, (∀ i j, ¬ s.r i j → (M) i j = 0) ∧
      ∀ a, Indecomposable ((M).submatrix (fun i : {i // s.r i a} => i.val)
        (fun j : {j // s.r j a} => j.val)) := by
  refine ⟨blocks (B.left_nonneg hx) (B.linked_symm hu hx), fun i j ne =>
    by_contra fun e => ne (edge _ e), block_indecomposable (B.left_nonneg hx)
      (B.linked_symm hu hx)⟩

theorem powerGenerates_iff_indecomposable :
    B.toPositiveBasis.PowerGenerates x ↔ Indecomposable (M) := by
  rw [indecomposable_iff (B.left_nonneg hx)]
  constructor
  · intro h i j
    obtain ⟨l,hl⟩ := (B.isTransitive_of_unital hu j i).2
    obtain ⟨n,hn⟩ := h l
    refine ⟨n,?_⟩
    rw [← map_pow, Algebra.leftMulMatrix_eq_repr_mul]
    exact B.mul_coord_ne_zero (B.pow_coords_nonneg hx n) (B.basis_coords_nonneg j)
      hn (by simp : B.basis.repr (B.basis j) j ≠ 0) hl
  · intro h i
    obtain ⟨u,e⟩ := hu
    obtain ⟨n,hn⟩ := h i u
    rw [← map_pow, Algebra.leftMulMatrix_eq_repr_mul,e,mul_one] at hn
    exact ⟨n,hn⟩

end BasedRingData

end CatLib
