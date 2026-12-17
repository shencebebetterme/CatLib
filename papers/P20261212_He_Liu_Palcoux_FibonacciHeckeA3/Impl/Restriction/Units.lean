/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Evaluation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Counting dimension-one columns of the evaluation matrix

An invertible endofunctor has evaluation supported simply on a minimum.
At ranks 10, 12 and 24, two test rows leave room for just one such column.
At rank 16 each of the two minima supports a single column.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Evaluation
open CategoryTheory MonoidalCategory Matrix Actions
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {I J : Type*} [Fintype I] [Fintype J]
    (F : Matrix I J ℤ) (nn : ∀ i j, 0 ≤ F i j)

def Single (a : I) (j : J) : Prop := ∀ i, F i j = if i = a then 1 else 0

omit [Fintype I] [Fintype J] in
theorem single_iff (a : I) (j : J) :
    Single F a j ↔ F a j = 1 ∧ ∀ i, i ≠ a → F i j = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using h a,fun i ne => by simpa [ne] using h i⟩
  · rintro ⟨one,zero⟩ i
    split
    · subst i; exact one
    · exact zero i ‹_›

omit [Fintype J] in
include nn in
theorem unit_iff (h : I → ℕ) (j : J) :
    (∑ i, (F i j : ℝ) * φ ^ h i) = 1 ↔ ∃ i, h i = 0 ∧ Single F i j := by
  constructor
  · intro s
    let f (i) := (F i j : ℝ) * φ ^ h i
    have p (i) : 0 ≤ f i := mul_nonneg (by exact_mod_cast nn i j)
      (pow_nonneg Real.goldenRatio_pos.le _)
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ i, f i) ≠ 0 by rw [show (∑ i, f i) = 1 from s]; norm_num)
    have lo : 1 ≤ (F a j : ℝ) := by
      have nz : F a j ≠ 0 := fun e => ha (by simp [f,e])
      have := nn a j
      exact_mod_cast (show (1 : ℤ) ≤ F a j by omega)
    have hi : f a ≤ 1 :=
      (Finset.single_le_sum (f := f) (fun i _ => p i) (Finset.mem_univ a)).trans_eq s
    have e : h a = 0 := by
      by_contra ne
      exact hi.not_gt (one_lt_mul_of_le_of_lt lo (one_lt_pow₀ Real.one_lt_goldenRatio ne))
    have one : F a j = 1 := by
      simp [f,e] at hi
      exact_mod_cast le_antisymm hi lo
    refine ⟨a,e,(single_iff F a j).mpr ⟨one,fun i ne => ?_⟩⟩
    have t : ∑ k ∈ Finset.univ.erase a, f k = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), show (∑ i, f i) = 1 from s]
      simp [f,e,one]
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => p k)).mp t i
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    exact_mod_cast (mul_eq_zero.mp z).resolve_right (pow_ne_zero _ Real.goldenRatio_pos.ne')
  · rintro ⟨a,e,s⟩
    unfold Single at s
    simp [s,ite_mul,e]

theorem card_as_sum (P : J → Prop) :
    (Nat.card {j // P j} : ℤ) = ∑ j, if P j then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

omit [Fintype I] in
include nn in
theorem entry_le (a b : I) (j : J) : F a j * F b j ≤ F a ⬝ᵥ F b :=
  Finset.single_le_sum (f := fun k => F a k * F b k)
    (fun k _ => mul_nonneg (nn _ k) (nn _ k)) (Finset.mem_univ _)

variable {r : Model} (A : Matrix (Fin r.rank) J ℤ)
  (pos : ∀ i j, 0 ≤ A i j) (gram : A * Aᵀ = r.leftGram)
  (P : J → Prop) (unit : ∀ j, P j ↔ ∃ i, r.triple.height i = 0 ∧ Single A i j)

include pos gram unit in
theorem unique_of_test (a b c : Fin r.rank)
    (nonempty : ∃ j, P j)
    (mn : ∀ i, r.triple.height i = 0 → i = a) (ab : b ≠ a) (ac : c ≠ a)
    (g : r.leftGram a a - r.leftGram a b - r.leftGram a c = 1)
    (x : r.leftGram a b ≤ 1) (y : r.leftGram a c ≤ 1) (z : r.leftGram b c = 0) :
    Nat.card {j // P j} = 1 := by
  have G (u v) : A u ⬝ᵥ A v = r.leftGram u v :=
    congrArg (fun B => B u v) gram
  have h (j : J) : (if P j then 1 else (0 : ℤ)) ≤
      A a j * A a j - A a j * A b j - A a j * A c j := by
    split
    · obtain ⟨i,hi,s⟩ := (unit j).mp ‹_›
      obtain rfl := mn i hi
      obtain ⟨u,v⟩ := (single_iff ..).mp s
      rw [u,v _ ab,v _ ac]; decide
    have e : A b j * A c j = 0 :=
      le_antisymm ((entry_le A pos b c j).trans_eq ((G b c).trans z))
        (mul_nonneg (pos _ _) (pos _ _))
    have p := (entry_le A pos a b j).trans ((G a b).le.trans x)
    have q := (entry_le A pos a c j).trans ((G a c).le.trans y)
    by_cases ha : A a j = 0
    · simp [ha]
    have ha1 : A a j * A a j ≥ 1 := by
      have : 1 ≤ A a j := by have := pos a j; omega
      nlinarith
    rcases mul_eq_zero.mp e with t | t <;> rw [t] <;> linarith
  have le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [← card_as_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at le
  change (Nat.card {j // P j} : ℤ) ≤ A a ⬝ᵥ A a - A a ⬝ᵥ A b - A a ⬝ᵥ A c at le
  rw [G, G, G, g] at le
  have lt : 0 < Nat.card {j // P j} := by
    obtain ⟨j,q⟩ := nonempty
    exact Nat.card_pos_iff.mpr ⟨⟨⟨j,q⟩⟩,inferInstance⟩
  omega

include pos gram in
theorem count_single (a p : Fin r.rank)
    (s : r.leftGram a a = 2) (b : r.leftGram a p = 1)
    (neigh : ∀ i, i = a ∨ r.leftGram a i = 0 ∨
      r.leftGram i i - r.leftGram p i - (r.leftGram i p - r.leftGram p p) = 0) :
    (∑ j, if Single A a j then (1 : ℤ) else 0) = 1 := by
  have g (i k) : A i ⬝ᵥ A k = r.leftGram i k :=
    congrArg (fun B => B i k) gram
  have ne : p ≠ a := by rintro rfl; omega
  have test (j : J) : (if Single A a j then (1 : ℤ) else 0) =
      A a j * A a j - A a j * A p j := by
    split
    · obtain ⟨one,zero⟩ := (single_iff ..).mp ‹_›
      rw [one,zero _ ne]; decide
    rename_i no
    by_cases zero : A a j = 0
    · simp [zero]
    have u := (entry_le A pos a a j).trans_eq ((g a a).trans s)
    have v := (entry_le A pos a p j).trans_eq ((g a p).trans b)
    have one : A a j = 1 := by
      have : 1 ≤ A a j := by have := pos a j; omega
      nlinarith
    rw [one,one_mul] at v
    have pn : A p j ≠ 0 := by
      intro z
      apply no
      refine (single_iff ..).mpr ⟨one,fun i ni => ?_⟩
      rcases neigh i with h | h | h
      · exact (ni h).elim
      · have hi := (entry_le A pos a i j).trans_eq ((g a i).trans h)
        rw [one,one_mul] at hi
        exact hi.antisymm (pos i j)
      · have eq : A i - A p = 0 := by
          apply dotProduct_self_eq_zero.mp
          simp only [sub_dotProduct, dotProduct_sub, g]
          exact h
        rw [sub_eq_zero.mp eq,z]
    have := pos p j
    rw [one,one_mul,one_mul]
    omega
  simp only [test, Finset.sum_sub_distrib]
  change A a ⬝ᵥ A a - A a ⬝ᵥ A p = _
  rw [g,g,s,b]; decide

include pos gram unit in
theorem two_of_test (a b p : Fin r.rank)
    (mn : ∀ i, r.triple.height i = 0 ↔ i = a ∨ i = b) (ne : b ≠ a)
    (test : ∀ k, k = a ∨ k = b → r.leftGram k k = 2 ∧ r.leftGram k p = 1 ∧
      ∀ i, i = k ∨ r.leftGram k i = 0 ∨
        r.leftGram i i - r.leftGram p i - (r.leftGram i p - r.leftGram p p) = 0) :
    Nat.card {j // P j} = 2 := by
  have t (j : J) : (if P j then (1 : ℤ) else 0) =
      (if Single A a j then (1 : ℤ) else 0) + (if Single A b j then (1 : ℤ) else 0) := by
    have e : P j ↔ Single A a j ∨ Single A b j := by
      simp only [unit, mn, or_and_right, exists_or, exists_eq_left]
    have bad (x : Single A a j) (y : Single A b j) : False := by
      have := ((single_iff ..).mp x).2 b ne
      have := ((single_iff ..).mp y).1
      omega
    by_cases x : Single A a j
    · simp [x,e]; exact bad x
    · simp [x,e]
  obtain ⟨s,b₁,t₁⟩ := test a (.inl rfl)
  obtain ⟨u,b₂,t₂⟩ := test b (.inr rfl)
  apply Int.ofNat_inj.mp
  rw [card_as_sum]
  simp only [t, Finset.sum_add_distrib, count_single A pos gram a p s b₁ t₁,
    count_single A pos gram b p u b₂ t₂]
  decide

include pos gram unit in
theorem one (hr : r.rank = 10 ∨ r.rank = 12 ∨ r.rank = 24)
    (nonempty : ∃ j, P j) : Nat.card {j // P j} = 1 := by
  have cases : r = .r10 ∨ r = .r12 ∨ r = .r24 := by
    have h : ∀ r : Model, (r.rank = 10 ∨ r.rank = 12 ∨ r.rank = 24) →
        r = .r10 ∨ r = .r12 ∨ r = .r24 := by intro r; cases r <;> decide
    exact h r hr
  rcases cases with rfl|rfl|rfl
  · refine unique_of_test A pos gram P unit (0 : Fin 10) (1 : Fin 10) (2 : Fin 10) nonempty ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  · refine unique_of_test A pos gram P unit (0 : Fin 12) (1 : Fin 12) (2 : Fin 12) nonempty ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel
  · refine unique_of_test A pos gram P unit (0 : Fin 24) (1 : Fin 24) (2 : Fin 24) nonempty ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      decide +kernel

include pos gram unit in
theorem sixteen (hr : r.rank = 16) : Nat.card {j // P j} = 2 := by
  have cases : r = .r16 ∨ r = .r16' :=
    (show ∀ q : Model, q.rank = 16 → q = .r16 ∨ q = .r16' from by
      intro q; cases q <;> decide) _ hr
  rcases cases with rfl|rfl
  · refine two_of_test A pos gram P unit (0 : Fin 16) (4 : Fin 16) (1 : Fin 16) ?_ ?_ ?_ <;> decide +kernel
  · refine two_of_test A pos gram P unit (0 : Fin 16) (4 : Fin 16) (1 : Fin 16) ?_ ?_ ?_ <;> decide +kernel

end CatLib.MoritaClassification.Evaluation
