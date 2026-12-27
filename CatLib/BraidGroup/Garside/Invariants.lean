/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/ExponentSum, Braid/Perm, Braid/GarsideValues, Braid/PositiveSubmonoid.
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Permutation
public import CatLib.BraidGroup.Garside
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Fin.Basic
public import CatLib.BraidGroup.Positive

@[expose] public section

namespace CatLib.ArtinBraid
namespace GroupOn
variable {n : ℕ}

/-- Each positive crossing contributes one to the writhe. -/
@[simp]
theorem writhe_σ (i : Fin (n - 1)) : writhe n (σ i) = Multiplicative.ofAdd 1 :=
  writhe_generator n i

/-- The exponent sum of a generator, as an integer. -/
theorem toAdd_writhe_σ (i : Fin (n - 1)) :
    Multiplicative.toAdd (writhe n (σ i)) = 1 := by
  rw [writhe_σ]; rfl

/-- The exponent sum of the inverse of a generator is `-1`. -/
theorem toAdd_writhe_σ_inv (i : Fin (n - 1)) :
    Multiplicative.toAdd (writhe n (σ i)⁻¹) = -1 := by
  rw [map_inv, writhe_σ]; rfl

/-- The exponent sum of a product is the sum of the exponent sums. -/
theorem toAdd_writhe_mul (a b : GroupOn n) :
    Multiplicative.toAdd (writhe n (a * b)) =
      Multiplicative.toAdd (writhe n a) + Multiplicative.toAdd (writhe n b) := by
  rw [map_mul]; rfl

/-- The exponent sum of an inverse is the negative of the exponent sum. -/
theorem toAdd_writhe_inv (a : GroupOn n) :
    Multiplicative.toAdd (writhe n a⁻¹) = -Multiplicative.toAdd (writhe n a) := by
  rw [map_inv]; rfl

end GroupOn
end CatLib.ArtinBraid

namespace CatLib.ArtinBraid
namespace GroupOn
variable {n : ℕ}

/-- The permutation of the generator `σ i`, written as a transposition. -/
theorem endpointPerm_σ_eq_swap (i : Fin (n - 1)) :
    endpointPerm n (σ i) = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
  by simp [endpointPerm, AdjacentRelations.transposition, GroupOn.σ,show i.val + 1 < n by omega]

/-- The permutation of `σ i` sends the point `i` to the point `i + 1`. -/
theorem endpointPerm_σ_apply_left (i : Fin (n - 1)) :
    endpointPerm n (σ i) ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
  rw [endpointPerm_σ_eq_swap, Equiv.swap_apply_left]

/-- The permutation of `σ i` sends the point `i + 1` to the point `i`. -/
theorem endpointPerm_σ_apply_right (i : Fin (n - 1)) :
    endpointPerm n (σ i) ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
  rw [endpointPerm_σ_eq_swap, Equiv.swap_apply_right]

/-- The permutation of `σ i` fixes every point other than `i` and `i + 1`. -/
theorem endpointPerm_σ_apply_of_ne (i : Fin (n - 1)) (x : Fin n) (h₁ : x.val ≠ i.val)
    (h₂ : x.val ≠ i.val + 1) : endpointPerm n (σ i) x = x := by
  rw [endpointPerm_σ_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (congrArg Fin.val h))
    (fun h => h₂ (congrArg Fin.val h))

end GroupOn
end CatLib.ArtinBraid

/-!
# Exponent sum and permutation of the Garside element, and fractions of positive braids

For the Garside element `Δ_n` of the braid group on `n` strands this file proves:

* `CatLib.ArtinBraid.garside_inv_mul_σ_mul_garside`: conjugation by `Δ_n` is the symmetry
  `σ i ↦ σ (n - 2 - i)`;
* `CatLib.ArtinBraid.exists_garside_pow_mul_mem`: every braid becomes positive after multiplication by a
  power of `Δ_n`;
* `CatLib.ArtinBraid.toAdd_writhe_garside`: the exponent sum of `Δ_n` is `n (n - 1) / 2`;
* `CatLib.ArtinBraid.endpointPerm_garside`: the permutation of `Δ_n` is the reversal `i ↦ n - 1 - i`;
* `CatLib.ArtinBraid.garside_eq_prod_ascending`: `Δ_n` is the product of the ascending blocks
  `(σ 0 ⋯ σ (n - 2)) (σ 0 ⋯ σ (n - 3)) ⋯ (σ 0)`.

It starts with `CatLib.ArtinBraid.GroupOn.endpointPerm_σ_apply_val`, the value at a point of the permutation of
a generator as a single formula by cases that `omega` can work with.
-/

namespace CatLib.ArtinBraid

variable {n : ℕ}

namespace GroupOn

/-- The value at a point `x` of the permutation of the generator `σ i`, as a natural number:
`i + 1` at `i`, `i` at `i + 1`, and `x` elsewhere. -/
theorem endpointPerm_σ_apply_val (i : Fin (n - 1)) (x : Fin n) :
    (endpointPerm n (σ i) x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  by_cases h1 : x.val = i.val
  · have hx : x = ⟨i.val, by omega⟩ := Fin.ext h1
    rw [ite_eq_left h1, hx, endpointPerm_σ_apply_left]
  · by_cases h2 : x.val = i.val + 1
    · have hx : x = ⟨i.val + 1, by omega⟩ := Fin.ext h2
      rw [ite_eq_right h1, ite_eq_left h2, hx, endpointPerm_σ_apply_right]
    · rw [ite_eq_right h1, ite_eq_right h2, endpointPerm_σ_apply_of_ne i x h1 h2]

end GroupOn

/-- Conjugation by the Garside element is the symmetry `σ i ↦ σ (n - 2 - i)`. -/
theorem garside_inv_mul_σ_mul_garside (i : Fin (n - 1)) :
    (garside n)⁻¹ * GroupOn.σ i * garside n = GroupOn.σ i.rev := by
  rw [mul_assoc, σ_mul_garside, inv_mul_cancel_left]

/-- A positive braid can be moved across a power of the Garside element and stays positive. -/
theorem exists_garside_pow_mul_eq {x : GroupOn n} (hx : x ∈ positiveSubmonoid n) (j : ℕ) :
    ∃ y ∈ positiveSubmonoid n, garside n ^ j * x = y * garside n ^ j := by
  rw [← genSubmonoid_adjacent] at hx
  obtain ⟨y, hy, h⟩ := (artinFamily_adjacent n).exists_halfTwist_pow_mul le_rfl j hx
  rw [genSubmonoid_adjacent] at hy
  exact ⟨y, hy, by rw [garside_eq_halfTwist, h]⟩

/-- Every positive braid divides a power of the Garside element on the left, with a positive
quotient. -/
theorem exists_mul_eq_garside_pow {x : GroupOn n} (hx : x ∈ positiveSubmonoid n) :
    ∃ r ∈ positiveSubmonoid n, ∃ j : ℕ, x * r = garside n ^ j := by
  rw [← genSubmonoid_adjacent] at hx
  obtain ⟨r, hr, j, h⟩ := (artinFamily_adjacent n).exists_mul_eq_pow le_rfl hx
  rw [genSubmonoid_adjacent] at hr
  exact ⟨r, hr, j, by rw [garside_eq_halfTwist, h]⟩

/-- Every braid becomes positive after multiplication by a power of the Garside element: each
braid is a negative power of `Δ_n` times a positive braid. -/
theorem exists_garside_pow_mul_mem (β : GroupOn n) :
    ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n := by
  have h : ∀ β ∈ Subgroup.closure (Set.range (GroupOn.σ : Fin (n - 1) → GroupOn n)),
      ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n := by
    intro β hβ
    induction hβ using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨0, by rw [pow_zero, one_mul]; exact σ_mem_positiveSubmonoid i⟩
    | one => exact ⟨0, by rw [pow_zero, one_mul]; exact Submonoid.one_mem _⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨b, hb⟩ := ihz
      obtain ⟨y', hy', h⟩ := exists_garside_pow_mul_eq ha b
      refine ⟨b + a, ?_⟩
      have h1 : garside n ^ (b + a) * (y * z) = y' * (garside n ^ b * z) := by
        rw [pow_add, mul_assoc, ← mul_assoc (garside n ^ a), ← mul_assoc (garside n ^ b), h]
        simp only [mul_assoc]
      rw [h1]
      exact Submonoid.mul_mem _ hy' hb
    | inv y _ ihy =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨r, hr, j, hj⟩ := exists_mul_eq_garside_pow ha
      obtain ⟨r', hr', h⟩ := exists_garside_pow_mul_eq hr j
      refine ⟨j, ?_⟩
      have h1 : y⁻¹ = r * (garside n ^ j)⁻¹ * garside n ^ a := by
        have h2 : r * (garside n ^ j)⁻¹ = (garside n ^ a * y)⁻¹ := by
          rw [eq_comm, inv_eq_iff_mul_eq_one, ← mul_assoc, hj, mul_inv_cancel]
        rw [h2, mul_inv_rev, inv_mul_cancel_right]
      have h3 : garside n ^ j * y⁻¹ = r' * garside n ^ a := by
        rw [h1, ← mul_assoc, ← mul_assoc, h, mul_inv_cancel_right]
      rw [h3]
      exact Submonoid.mul_mem _ hr' (Submonoid.pow_mem _ (garside_mem_positiveSubmonoid n) a)
  exact h β (by rw [GroupOn.closure_range_σ]; exact Subgroup.mem_top β)

/-! ### Exponent sum -/

/-- A homomorphism to a commutative monoid that takes the value `c` on `s 0, …, s (k - 1)`
takes the value `c ^ k` on their ascending product. -/
theorem map_ascProd_of_forall_eq {M N : Type*} [Monoid M] [CommMonoid N] (φ : M →* N)
    (s : ℕ → M) (c : N) (k : ℕ) (h : ∀ i, i < k → φ (s i) = c) :
    φ (Garside.ascProd s k) = c ^ k := by
  induction k with
  | zero => rw [Garside.ascProd_zero, map_one, pow_zero]
  | succ k ih =>
    rw [Garside.ascProd_succ, map_mul, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k), pow_succ]

/-- A homomorphism to a commutative monoid that takes the value `c` on `s 0, …, s (k - 1)`
takes the value `c ^ (0 + 1 + ⋯ + k)` on their half twist. -/
theorem map_halfTwist_of_forall_eq {M N : Type*} [Monoid M] [CommMonoid N] (φ : M →* N)
    (s : ℕ → M) (c : N) (k : ℕ) (h : ∀ i, i < k → φ (s i) = c) :
    φ (Garside.halfTwist s k) = c ^ (∑ i ∈ Finset.range (k + 1), i) := by
  induction k with
  | zero => simp [Garside.halfTwist]
  | succ k ih =>
    rw [Garside.halfTwist_succ, map_mul, map_ascProd_of_forall_eq φ s c (k + 1) h,
      ih fun i hi => h i (Nat.lt_succ_of_lt hi), ← pow_add, Finset.sum_range_succ _ (k + 1),
      add_comm]

/-- The exponent sum of the Garside element `Δ_n` is `n (n - 1) / 2`. -/
theorem toAdd_writhe_garside (n : ℕ) :
    Multiplicative.toAdd (writhe n (garside n)) =
      ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rw [garside_eq_halfTwist, map_halfTwist_of_forall_eq (writhe n) (adjacent n)
    (Multiplicative.ofAdd 1) (n - 1) fun i hi => by
      rw [GroupOn.adjacent_of_lt hi, GroupOn.writhe_σ],
    Finset.sum_range_id, ← ofAdd_nsmul, toAdd_ofAdd]
  rcases n with _ | n
  · simp
  · simp [Nat.mul_comm]

/-! ### Permutation -/

/-- The permutation of the `k`-th member of the family of Artin generators, evaluated at a
point and read as a natural number. -/
theorem endpointPerm_adjacent_apply_val {k : ℕ} (hk : k < n - 1) (x : Fin n) :
    (endpointPerm n (adjacent n k) x).val =
      if x.val = k then k + 1 else if x.val = k + 1 then k else x.val := by
  rw [GroupOn.adjacent_of_lt hk, GroupOn.endpointPerm_σ_apply_val]

/-- The permutation of `σ 0 * ⋯ * σ (k - 1)` is the cycle `k ↦ 0 ↦ 1 ↦ ⋯ ↦ k`. -/
theorem endpointPerm_ascProd_apply_val {k : ℕ} (hk : k ≤ n - 1) (x : Fin n) :
    (endpointPerm n (Garside.ascProd (adjacent n) k) x).val =
      if x.val < k then x.val + 1 else if x.val = k then 0 else x.val := by
  induction k generalizing x with
  | zero =>
    rw [Garside.ascProd_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    have hk' : k < n - 1 := hk
    rw [Garside.ascProd_succ, map_mul, Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hk),
      endpointPerm_adjacent_apply_val hk']
    split_ifs <;> omega

/-- The permutation of the half twist on `σ 0, …, σ (k - 1)` reverses the points `0, …, k`
and fixes the others. -/
theorem endpointPerm_halfTwist_apply_val {k : ℕ} (hk : k ≤ n - 1) (x : Fin n) :
    (endpointPerm n (Garside.halfTwist (adjacent n) k) x).val =
      if x.val ≤ k then k - x.val else x.val := by
  induction k generalizing x with
  | zero =>
    rw [Garside.halfTwist_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    rw [Garside.halfTwist_succ, map_mul, Equiv.Perm.mul_apply, endpointPerm_ascProd_apply_val hk,
      ih (Nat.le_of_succ_le hk)]
    split_ifs <;> omega

/-- The permutation of the Garside element is the reversal `i ↦ n - 1 - i` of the points. -/
theorem endpointPerm_garside (n : ℕ) : endpointPerm n (garside n) = Fin.revPerm := by
  ext x
  rw [garside_eq_halfTwist, endpointPerm_halfTwist_apply_val le_rfl, Fin.revPerm_apply, Fin.val_rev]
  have := x.isLt
  split_ifs <;> omega

/-! ### The word with ascending blocks -/

/-- The ascending product of the first `a` members of a family is the product of the list of
these members. -/
theorem ascProd_eq_prod_map_range {M : Type*} [Monoid M] (s : ℕ → M) (a : ℕ) :
    Garside.ascProd s a = ((List.range a).map s).prod := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Garside.ascProd_succ, ih, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

/-- The half twist as the product of its ascending blocks, from the longest to the shortest. -/
theorem halfTwist_eq_prod_map_range {M : Type*} [Monoid M] (s : ℕ → M) (m : ℕ) :
    Garside.halfTwist s m = ((List.range m).map fun k => Garside.ascProd s (m - k)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Garside.halfTwist_succ, ih, List.range_succ_eq_map, List.map_cons, List.prod_cons,
      List.map_map, Nat.sub_zero]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right]

/-- The first `a` Artin generators, as a list. -/
theorem map_σ_take_finRange (a : ℕ) (ha : a ≤ n - 1) :
    ((List.finRange (n - 1)).take a).map GroupOn.σ = (List.range a).map (adjacent n) := by
  have h1 : (GroupOn.σ : Fin (n - 1) → GroupOn n) = adjacent n ∘ Fin.val := by
    funext i
    exact (adjacent_eq i).symm
  rw [h1, ← List.map_map, List.map_take, List.map_coe_finRange_eq_range, List.take_range,
    min_eq_left ha]

/-- The Garside element is the product of the ascending blocks
`(σ 0 ⋯ σ (n - 2)) (σ 0 ⋯ σ (n - 3)) ⋯ (σ 0)`: the block number `k` is the product of the first
`n - 1 - k` generators. -/
theorem garside_eq_prod_ascending (n : ℕ) :
    garside n = ((List.range (n - 1)).map fun k =>
      (((List.finRange (n - 1)).take (n - 1 - k)).map GroupOn.σ).prod).prod := by
  rw [garside_eq_halfTwist, halfTwist_eq_prod_map_range]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [ascProd_eq_prod_map_range, map_σ_take_finRange _ (Nat.sub_le _ _)]

end CatLib.ArtinBraid

/-!
# The submonoid of positive braids

A braid is positive exactly when it is a product of a list of Artin generators. The exponent
sum of such a product is the number of factors, so the exponent sum of a positive braid is not
negative and vanishes only at the trivial braid. Hence inverses of generators are not positive,
a positive braid with a positive inverse is trivial, and for at least two strands the positive
braids form a proper submonoid, although they generate the braid group.
-/

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- A braid is positive exactly when it is the product of a list of Artin generators. -/
theorem mem_positiveSubmonoid_iff_exists_list {x : GroupOn n} :
    x ∈ positiveSubmonoid n ↔ ∃ w : List (Fin (n - 1)), x = (w.map GroupOn.σ).prod := by
  constructor
  · intro hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨[i], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨u, rfl⟩ := ihy
      obtain ⟨v, rfl⟩ := ihz
      exact ⟨u ++ v, by simp⟩
  · rintro ⟨w, rfl⟩
    exact prod_map_σ_mem_positiveSubmonoid w

/-- The braid of a word all of whose letters are generators, none inverted, is the product of
these generators. -/
theorem mk_map_true_eq_prod (w : List (Fin (n - 1))) :
    GroupOn.mk n (FreeGroup.mk (w.map fun i => (i, true))) = (w.map GroupOn.σ).prod := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    have h : (FreeGroup.mk ((i :: w).map fun i => (i, true)) : FreeGroup (Fin (n - 1))) =
        FreeGroup.of i * FreeGroup.mk (w.map fun i => (i, true)) := rfl
    rw [h, map_mul, ih, GroupOn.mk_of, List.map_cons, List.prod_cons]

/-- A braid is positive exactly when it is the braid of a word, given by its list of letters,
that has no inverse letter. -/
theorem mem_positiveSubmonoid_iff_exists_word {x : GroupOn n} :
    x ∈ positiveSubmonoid n ↔
      ∃ w : List (Fin (n - 1)),
        x = GroupOn.mk n (FreeGroup.mk (w.map fun i => (i, true))) := by
  rw [mem_positiveSubmonoid_iff_exists_list]
  simp only [mk_map_true_eq_prod]

/-- The exponent sum of a product of Artin generators is the number of factors. -/
theorem toAdd_writhe_prod_map_σ (w : List (Fin (n - 1))) :
    Multiplicative.toAdd (writhe n (w.map GroupOn.σ).prod) = w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, GroupOn.toAdd_writhe_mul, ih,
      GroupOn.toAdd_writhe_σ, List.length_cons, Nat.cast_succ, add_comm]

/-- The exponent sum of a positive braid is not negative. -/
theorem toAdd_writhe_nonneg {x : GroupOn n} (hx : x ∈ positiveSubmonoid n) :
    0 ≤ Multiplicative.toAdd (writhe n x) := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hx
  rw [toAdd_writhe_prod_map_σ]
  exact Int.natCast_nonneg _

/-- The only positive braid of exponent sum zero is the trivial braid. -/
theorem eq_one_of_mem_of_writhe_eq_one {x : GroupOn n} (hx : x ∈ positiveSubmonoid n)
    (h : writhe n x = 1) : x = 1 := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hx
  have h1 := toAdd_writhe_prod_map_σ w
  rw [h, toAdd_one] at h1
  have h2 : w.length = 0 := by exact_mod_cast h1.symm
  rw [List.length_eq_zero_iff.1 h2]
  rfl

/-- The inverse of an Artin generator is not a positive braid. -/
theorem σ_inv_notMem_positiveSubmonoid (i : Fin (n - 1)) :
    (GroupOn.σ i)⁻¹ ∉ positiveSubmonoid n := by
  intro h
  have h1 := toAdd_writhe_nonneg h
  rw [GroupOn.toAdd_writhe_σ_inv] at h1
  omega

/-- A positive braid whose inverse is also positive is trivial. -/
theorem eq_one_of_mem_of_inv_mem {x : GroupOn n} (hx : x ∈ positiveSubmonoid n)
    (hx' : x⁻¹ ∈ positiveSubmonoid n) : x = 1 := by
  apply eq_one_of_mem_of_writhe_eq_one hx
  have h1 := toAdd_writhe_nonneg hx
  have h2 := toAdd_writhe_nonneg hx'
  rw [GroupOn.toAdd_writhe_inv] at h2
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  omega

/-- The positive braids generate the braid group. -/
theorem closure_positiveSubmonoid (n : ℕ) :
    Subgroup.closure (positiveSubmonoid n : Set (GroupOn n)) = ⊤ := by
  rw [eq_top_iff, ← GroupOn.closure_range_σ n]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact σ_mem_positiveSubmonoid i

/-- With at least two strands not every braid is positive. -/
theorem positiveSubmonoid_ne_top (hn : 2 ≤ n) : positiveSubmonoid n ≠ ⊤ := by
  intro h
  have h1 : (GroupOn.σ (⟨0, by omega⟩ : Fin (n - 1)))⁻¹ ∈ positiveSubmonoid n := by
    rw [h]
    exact Submonoid.mem_top _
  exact σ_inv_notMem_positiveSubmonoid _ h1

end CatLib.ArtinBraid
