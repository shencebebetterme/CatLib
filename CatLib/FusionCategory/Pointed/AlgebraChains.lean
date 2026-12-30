/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:42:41 +08:00
-/
module

public import CatLib.FusionCategory.CondensationChains
public import CatLib.FusionCategory.Pointed.AlgebraIndices

/-! # Ordered indices of pointed condensations

Below a pointed endpoint every ordered integer factorization of
the relative index is realized by a chain of connected étale algebras.
Saturated chains give the prime factors with multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory PointedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]
    {x y : CondensableAlgebraClass k C}

omit [IsAlgClosed k] in
theorem fpIndices_cons (s : LTSeries (CondensableAlgebraClass k C)) (h : x < s.head) :
    fpIndices (s.cons x h) = fpIndex x s.head :: fpIndices s := by
  unfold fpIndices
  rw [List.ofFn_congr (show (s.cons x h).length = s.length + 1 by simp), List.ofFn_succ]
  refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun i => ?_))
  · exact congrArg (fpIndex x) (s.cons_cast_succ x h 0)
  · exact congrArg₂ fpIndex (s.cons_cast_succ x h i.castSucc) (s.cons_cast_succ x h i.succ)

/-- Ordered factorization of the relative index yields a strict chain
with exactly the specified endpoints and indices. -/
theorem exists_series_of_factorization (le : x ≤ y) (p : pointedPart y = y)
    {l : List ℕ} (large : ∀ n ∈ l, 1 < n)
    (product : l.prod = (support x).val.relIndex (support y).val) :
    ∃ s : LTSeries (CondensableAlgebraClass k C), s.head = x ∧ s.last = y ∧
      fpIndices s = l.map Nat.cast := by
  induction l generalizing x with
  | nil =>
    have eq : x = y := le.antisymm (Subgroup.relIndex_eq_one.mp product.symm |>
      (le_iff_support_of_pointed p x).mpr)
    exact ⟨RelSeries.singleton _ x, rfl, eq, rfl⟩
  | cons n l ih =>
    rw [List.prod_cons] at product
    obtain ⟨z, h, g, eq⟩ := (exists_intermediate_iff_dvd le p n).mpr ⟨l.prod, product.symm⟩
    have hn := large n List.mem_cons_self
    have sub : x < z := lt_of_le_of_ne h fun e => by
      rw [(fpIndex_eq_one_iff h).mpr e] at eq
      exact hn.ne (by exact_mod_cast eq)
    rw [fpIndex_eq_relIndex h (pointedPart_eq_of_le g p)] at eq
    have initial := Nat.cast_injective (R := ℝ) eq
    have remaining : l.prod = (support z).val.relIndex (support y).val := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hn)
      rw [product, ← initial]
      exact (Subgroup.relIndex_mul_relIndex _ _ _ (support_mono h) (support_mono g)).symm
    obtain ⟨s, head, last, indices⟩ := ih g (fun m hm => large m (List.mem_cons_of_mem _ hm))
      remaining
    have step : x < s.head := head.symm ▸ sub
    refine ⟨s.cons x step, rfl, (s.last_cons _ _).trans last, ?_⟩
    rw [fpIndices_cons, head, indices, List.map_cons, fpIndex_eq_relIndex h
      (pointedPart_eq_of_le g p), initial]

variable (s : LTSeries (CondensableAlgebraClass k C))

/-- The index list of a saturated chain ending at a pointed algebra
is exactly the list of prime factors of its relative index, up to
permutation. Conversely this multiset forces saturation. -/
theorem saturated_iff_perm_primeFactorsList (p : pointedPart s.last = s.last) :
    (∀ i : Fin s.length, s i.castSucc ⋖ s i.succ) ↔
      (fpIndices s).Perm
        (((support s.head).val.relIndex (support s.last).val).primeFactorsList.map Nat.cast) := by
  let t (i : Fin s.length) := (support (s i.castSucc)).val.relIndex (support (s i.succ)).val
  have py (i : Fin s.length) : pointedPart (s i.succ) = s i.succ :=
    pointedPart_eq_of_le (s.monotone (Fin.le_last i.succ)) p
  have sub (i : Fin s.length) : s i.castSucc ≤ s i.succ := (s.step i).le
  have indices : fpIndices s = (List.ofFn t).map Nat.cast := by
    rw [fpIndices, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => fpIndex_eq_relIndex (sub i) (py i))
  have product : (List.ofFn t).prod = (support s.head).val.relIndex (support s.last).val := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_list_prod, ← indices, prod_fpIndices, fpIndex_eq_relIndex s.head_le_last p]
  rw [indices, List.map_perm_map_iff (Nat.cast_injective (R := ℝ))]
  constructor
  · intro h
    apply Nat.primeFactorsList_unique product
    exact List.forall_mem_ofFn_iff.mpr fun i =>
      (covBy_iff_relIndex_prime (sub i) (py i)).mp (h i)
  · intro perm i
    apply (covBy_iff_relIndex_prime (sub i) (py i)).mpr
    exact Nat.prime_of_mem_primeFactorsList
      (perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- Every ordering of the prime factors occurs without intermediate
steps, including the empty chain when the endpoints coincide. -/
theorem exists_saturated_series_iff (le : x ≤ y) (p : pointedPart y = y) (l : List ℕ) :
    (∃ q : LTSeries (CondensableAlgebraClass k C), q.head = x ∧ q.last = y ∧
      fpIndices q = l.map Nat.cast ∧ ∀ i : Fin q.length, q i.castSucc ⋖ q i.succ) ↔
    l.Perm ((support x).val.relIndex (support y).val).primeFactorsList := by
  constructor
  · rintro ⟨q, rfl, rfl, eq, sat⟩
    have perm := (saturated_iff_perm_primeFactorsList q p).mp sat
    rw [eq] at perm
    exact (List.map_perm_map_iff (Nat.cast_injective (R := ℝ))).mp perm
  · intro perm
    let := finiteUnits k C
    have large : ∀ n ∈ l, 1 < n :=
      fun _ h => (Nat.prime_of_mem_primeFactorsList (perm.mem_iff.mp h)).one_lt
    have nz : (support x).val.relIndex (support y).val ≠ 0 :=
      (show 0 < Nat.card ((support y).val ⧸ (support x).val.subgroupOf (support y).val)
        from Nat.card_pos).ne'
    have product := perm.prod_eq.trans (Nat.prod_primeFactorsList nz)
    obtain ⟨q, h, g, eq⟩ := exists_series_of_factorization le p large product
    refine ⟨q, h, g, eq, (saturated_iff_perm_primeFactorsList q (by rw [g, p])).mpr ?_⟩
    rw [eq, h, g]
    exact perm.map _

/-- The possible ordered indices of a strict chain with pointed
endpoint are all factorizations into integers greater than one. -/
theorem exists_series_iff_factorization (le : x ≤ y) (p : pointedPart y = y) (l : List ℕ) :
    (∃ q : LTSeries (CondensableAlgebraClass k C), q.head = x ∧ q.last = y ∧
      fpIndices q = l.map Nat.cast) ↔
    (∀ n ∈ l, 1 < n) ∧ l.prod = (support x).val.relIndex (support y).val := by
  refine ⟨?_, fun h => exists_series_of_factorization le p h.1 h.2⟩
  rintro ⟨q, rfl, rfl, eq⟩
  constructor
  · intro n hn
    have mem : (n : ℝ) ∈ fpIndices q := eq.symm ▸ List.mem_map.mpr ⟨n, hn, rfl⟩
    obtain ⟨i, h⟩ := List.mem_ofFn.mp mem
    have large : (2 : ℝ) ≤ n := h ▸ two_le_fpIndex (q.step i)
    exact_mod_cast large
  · apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_list_prod, ← eq, prod_fpIndices, fpIndex_eq_relIndex le p]

/-- The length is independent of the saturated chain chosen. -/
theorem length_of_pointed_saturated (p : pointedPart s.last = s.last)
    (sat : ∀ i : Fin s.length, s i.castSucc ⋖ s i.succ) :
    s.length = ((support s.head).val.relIndex (support s.last).val).primeFactorsList.length := by
  simpa only [length_fpIndices, List.length_map] using
    ((saturated_iff_perm_primeFactorsList s p).mp sat).length_eq

end CatLib.CondensableAlgebraClass
