module

public import papers.MoritaClassification.Actions.Incidence
import Mathlib.Tactic.Linarith

/-! # Reconstruction from the internal end

A nonnegative integral Gram factor with no zero columns is determined up to
column permutation as soon as one such factor has an integral left inverse.
This applies to all ten action profiles.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

open Matrix

/-- With a split integral Gram factor, every nonnegative realization without
zero columns is obtained by permuting those columns. -/
theorem equiv_of_gram {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (R : Matrix κ ι ℤ)
    (gram : F * Fᵀ = H * Hᵀ) (left : R * H = 1) (dom : ∀ j, ∃ i, F i j ≠ 0)
    (posF : ∀ i j, 0 ≤ F i j) (posH : ∀ i j, 0 ≤ H i j) :
    ∃ e : κ ≃ ν, ∀ i j, F i (e j) = H i j := by
  classical
  let E := R * F
  have orth : E * Eᵀ = 1 := by
    calc
      _ = R * (F * Fᵀ) * Rᵀ := by simp only [E, transpose_mul, Matrix.mul_assoc]
      _ = (R * H) * (R * H)ᵀ := by rw [gram]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [left, transpose_one, Matrix.one_mul]
  have recov : F * Eᵀ = H := by
    rw [show E = R * F from rfl, transpose_mul, ← Matrix.mul_assoc, gram, Matrix.mul_assoc,
      ← transpose_mul, left, transpose_one, Matrix.mul_one]
  have row (a : κ) : ∃ j, E a j ≠ 0 ∧ ∀ l, l ≠ j → E a l = 0 := by
    have h : ∑ i, E a i * E a i = 1 := by
      change (E * Eᵀ) a a = 1
      rw [orth, Matrix.one_apply_eq]
    obtain ⟨j, hj, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have nz : E a j ≠ 0 := fun z => hn (by simp [z])
    refine ⟨j, nz, fun l hl => ?_⟩
    rw [← Finset.add_sum_erase _ _ hj] at h
    have b := Finset.single_le_sum (s := Finset.univ.erase j)
      (f := fun i => E a i * E a i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
    have p : 0 < E a j * E a j := mul_self_pos.mpr nz
    have z := mul_self_nonneg (E a l)
    apply eq_zero_of_mul_self_eq_zero
    omega
  choose f nz van using row
  have prod (a : κ) (b : ν → ℤ) :
      ∑ l, b l * E a l = b (f a) * E a (f a) := by
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    intro i _ hi
    simp [van a i hi]
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have h : (E * Eᵀ) i j = 0 := by rw [orth, Matrix.one_apply_ne ne]
    change ∑ l, E i l * E j l = 0 at h
    rw [prod j (E i), ← eq] at h
    exact mul_ne_zero (nz i) (eq.symm ▸ nz j) h
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, (RankTen.card_of_gram F H R gram left dom).symm⟩
  refine ⟨Equiv.ofBijective f bij, fun i j => ?_⟩
  have h (a : ι) : H a j = F a (f j) * E j (f j) := by
    rw [← recov]
    exact prod j (F a)
  have t : E j (f j) * E j (f j) = 1 := by
    rw [← prod j (E j)]
    change (E * Eᵀ) j j = 1
    rw [orth, Matrix.one_apply_eq]
  have one : E j (f j) = 1 := by
    obtain ⟨a, ha⟩ := dom (f j)
    have h₁ := posH a j
    rw [h a] at h₁
    have p : 0 ≤ E j (f j) :=
      nonneg_of_mul_nonneg_right h₁ (lt_of_le_of_ne (posF _ _) (Ne.symm ha))
    nlinarith
  rw [h, one, mul_one]
  rfl

namespace Model

variable (r : Model)

/-- Applying a generator on the left to a cyclic vector can be expanded
using the right multiplication table, then acting on the root. -/
private def stepEntry (v : Fin 24) (c : Color) (j : Fin r.rank) : Prop :=
  weighted (fun z => r.triple.paths (word z) j r.root) (word v) (generator c) =
    r.triple.paths (c :: word v) j r.root

private instance (v : Fin 24) (c : Color) (j : Fin r.rank) :
    Decidable (r.stepEntry v c j) := by unfold stepEntry; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem step (v : Fin 24) (c : Color) (j : Fin r.rank) : r.stepEntry v c j := by
  revert v c j
  cases r <;> decide +kernel

private theorem multiply (v : Fin 24) (c : Color) (j : Fin r.rank) :
    ∑ l, (r.triple.N c j l : ℤ) * r.incidence v l =
      ∑ z, (rank24.paths (word v) (generator c) z : ℤ) * r.incidence z j := by
  have h := r.step v c j
  unfold stepEntry at h
  rw [weighted_eq, ← Triple.product_apply] at h
  change _ = (r.triple.N c * r.triple.product (word v)) j r.root at h
  rw [Matrix.mul_apply] at h
  simp only [Triple.product_apply] at h
  simpa only [Nat.cast_sum, Nat.cast_mul, incidence, Matrix.of_apply] using
    congrArg (Nat.cast : ℕ → ℤ) h.symm

/-- The action on all translates of the root determines the three matrices
because the translate multiplicities have a left inverse. -/
theorem recover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin 24 → Matrix ι ι ℤ) (base : R 0 = 1)
    (rule : ∀ v c, R v * R (generator c) =
      R (rank24.mate c v) +
        if rank24.height (rank24.mate c v) < rank24.height v then R v else 0)
    (m : ι) (e : Fin r.rank ≃ ι)
    (he : ∀ v j, R v (e j) m = r.incidence v j)
    (c : Color) (i j : Fin r.rank) :
    R (generator c) (e i) (e j) = (r.triple.N c i j : ℤ) := by
  let A : Matrix (Fin r.rank) (Fin r.rank) ℤ := Matrix.of fun i j => R (generator c) (e i) (e j)
  let B : Matrix (Fin r.rank) (Fin r.rank) ℤ := Matrix.of fun i j => (r.triple.N c i j : ℤ)
  have comm : r.incidence * Aᵀ = r.incidence * Bᵀ := by
    ext v t
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [transpose_apply, A, B, Matrix.of_apply, mul_comm (r.incidence v _)]
    rw [r.multiply]
    have expand : R (generator c) * R v =
        ∑ z, (rank24.paths (word v) (generator c) z : ℤ) • R z := by
      rw [← Regular.expand R rule, Regular.act_word R base rule]
    have entry := congrArg (fun M : Matrix ι ι ℤ => M (e t) m) expand
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, he] at entry
    rw [← e.sum_comp] at entry
    simp only [he] at entry
    exact entry
  have h : Aᵀ = Bᵀ := by
    simpa only [← Matrix.mul_assoc, r.extraction_left, Matrix.one_mul] using
      congrArg (fun M => r.extraction * M) comm
  exact congrArg (fun M : Matrix (Fin r.rank) (Fin r.rank) ℤ => M j i) h

end Model

end CatLib.MoritaClassification.Actions
