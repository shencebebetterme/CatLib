/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/NatFamily, Braid/Garside.
-/
module

public import CatLib.BraidGroup.Words
public import CatLib.BraidGroup.Positive
public import CatLib.BraidGroup.HalfTwist
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

namespace CatLib.ArtinBraid
namespace GroupOn

theorem adjacent_of_lt {n k : ℕ} (h : k < n - 1) : adjacent n k = σ ⟨k, h⟩ :=
  adjacent_eq ⟨k, h⟩

end GroupOn
end CatLib.ArtinBraid

/-!
# The Garside element of the braid group

The Garside element `CatLib.ArtinBraid.garside n` is identified with the half twist of the family of Artin
generators in the sense of `CatLib.BraidGroup.HalfTwist`. From this follow: the second
standard word for it, the flip `σ i * Δ = Δ * σ (n - 2 - i)`, the centrality of `Δ ^ 2`, and
that every generator divides `Δ` on both sides with a positive quotient.
-/

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- The family of Artin generators satisfies the braid relations. -/
theorem artinFamily_adjacent (n : ℕ) : Garside.ArtinFamily (adjacent n) (n - 1) where
  comm i j hij _ := (adjacent_far n i j hij).eq
  braid i hi := adjacent_braid n i (by omega)

/-- The product of `s (a + m - 1), …, s (a + 1), s a` in this order is a descending product
of the shifted family. -/
theorem prod_reverse_range'_eq_descProd {M : Type*} [Monoid M] (s : ℕ → M) (a m : ℕ) :
    ((List.range' a m).reverse.map s).prod = Garside.descProd (fun i => s (i + a)) m := by
  induction m with
  | zero => simp [Garside.descProd]
  | succ m ih =>
    rw [List.range'_1_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, Garside.descProd_succ, add_comm a m]

/-- The indices from `k` on, among the first `m` natural numbers. -/
theorem filter_le_finRange_map_val (m : ℕ) (k : Fin m) :
    ((List.finRange m).filter fun j => k ≤ j).map Fin.val = List.range' k.val (m - k.val) := by
  have h1 : ((List.finRange m).filter fun j => k ≤ j).map Fin.val =
      ((List.finRange m).map Fin.val).filter fun j => k.val ≤ j := by
    rw [List.filter_map]
    congr 1
  rw [h1, List.map_coe_finRange_eq_range]
  have h2 : List.range m = List.range' 0 k.val ++ List.range' k.val (m - k.val) := by
    have h := List.range'_append_1 (s := 0) (m := k.val) (n := m - k.val)
    rw [zero_add] at h
    rw [List.range_eq_range', h]
    congr 1
    omega
  rw [h2, List.filter_append]
  have h3 : (List.range' 0 k.val).filter (fun j => decide (k.val ≤ j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [List.mem_range'_1] at ha
    simp only [decide_eq_true_eq, not_le]
    omega
  have h4 : (List.range' k.val (m - k.val)).filter (fun j => decide (k.val ≤ j)) =
      List.range' k.val (m - k.val) := by
    rw [List.filter_eq_self]
    intro a ha
    simp only [List.mem_range'_1] at ha
    simp only [decide_eq_true_eq]
    omega
  rw [h3, h4, List.nil_append]

/-- A descending run of generators is a descending product of the shifted family of
generators. -/
theorem descendingRun_eq_descProd (k : Fin (n - 1)) :
    descendingRun k = Garside.descProd (fun i => adjacent n (i + k.val)) (n - 1 - k.val) := by
  have h1 : (GroupOn.σ : Fin (n - 1) → GroupOn n) = adjacent n ∘ Fin.val := by
    funext i
    exact (adjacent_eq i).symm
  rw [descendingRun, h1, ← List.map_map, List.map_reverse, filter_le_finRange_map_val,
    prod_reverse_range'_eq_descProd]

/-- The half twist in descending blocks, as a product of a list of descending products. -/
theorem halfTwistDesc_eq_prod {M : Type*} [Monoid M] (s : ℕ → M) (m : ℕ) :
    Garside.halfTwistDesc s m =
      ((List.range m).map fun k => Garside.descProd (fun i => s (i + k)) (m - k)).prod := by
  induction m generalizing s with
  | zero => simp [Garside.halfTwistDesc]
  | succ m ih =>
    rw [Garside.halfTwistDesc_succ, ih, List.range_succ_eq_map, List.map_cons, List.prod_cons,
      List.map_map]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply]
    have h1 : m + 1 - k.succ = m - k := by omega
    rw [h1]
    rfl

/-- The Garside element is the half twist, in descending blocks, of the family of Artin
generators. -/
theorem garside_eq_halfTwistDesc (n : ℕ) :
    garside n = Garside.halfTwistDesc (adjacent n) (n - 1) := by
  have h1 : (descendingRun : Fin (n - 1) → GroupOn n) =
      (fun k => Garside.descProd (fun i => adjacent n (i + k)) (n - 1 - k)) ∘ Fin.val := by
    funext k
    exact descendingRun_eq_descProd k
  rw [garside, h1, ← List.map_map, List.map_coe_finRange_eq_range, halfTwistDesc_eq_prod]

/-- The Garside element is also the product of the ascending runs
`(σ 0 * ⋯ * σ (n - 2)) * (σ 0 * ⋯ * σ (n - 3)) * ⋯ * σ 0`. -/
theorem garside_eq_halfTwist (n : ℕ) :
    garside n = Garside.halfTwist (adjacent n) (n - 1) := by
  rw [garside_eq_halfTwistDesc, (artinFamily_adjacent n).halfTwistDesc_eq le_rfl]

/-- Conjugation by the Garside element flips the generators:
`σ i * Δ = Δ * σ (n - 2 - i)`. -/
theorem σ_mul_garside (i : Fin (n - 1)) :
    GroupOn.σ i * garside n = garside n * GroupOn.σ i.rev := by
  have h := (artinFamily_adjacent n).mul_halfTwist (i := i.val) (k := n - 1) i.isLt le_rfl
  rw [← garside_eq_halfTwist, adjacent_eq] at h
  rw [h]
  congr 1
  change _ = generator n i.rev
  rw [← adjacent_eq i.rev, Fin.val_rev]
  congr 1
  omega

/-- Conjugation by the Garside element flips the generators:
`Δ * σ i = σ (n - 2 - i) * Δ`. -/
theorem garside_mul_σ (i : Fin (n - 1)) :
    garside n * GroupOn.σ i = GroupOn.σ i.rev * garside n := by
  have h := σ_mul_garside i.rev
  rw [Fin.rev_rev] at h
  exact h.symm

/-- The square of the Garside element commutes with every generator. -/
theorem garside_sq_mul_σ (i : Fin (n - 1)) :
    garside n ^ 2 * GroupOn.σ i = GroupOn.σ i * garside n ^ 2 := by
  rw [pow_two, mul_assoc, garside_mul_σ, ← mul_assoc, garside_mul_σ, Fin.rev_rev, mul_assoc]

/-- The square of the Garside element, the full twist, is central in the braid group. -/
theorem garside_sq_mem_center (n : ℕ) : garside n ^ 2 ∈ Subgroup.center (GroupOn n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ Subgroup.closure (Set.range (GroupOn.σ : Fin (n - 1) → GroupOn n)) := by
    rw [GroupOn.closure_range_σ]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact (garside_sq_mul_σ i).symm
  | one => simp
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x _ hx =>
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hx, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The submonoid generated by the family of Artin generators is the submonoid of positive
braids. -/
theorem genSubmonoid_adjacent (n : ℕ) :
    Garside.genSubmonoid (adjacent n) (n - 1) = positiveSubmonoid n := by
  unfold Garside.genSubmonoid positiveSubmonoid
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, (GroupOn.adjacent_of_lt hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.isLt, (adjacent_eq i).symm⟩

/-- Every generator divides the Garside element on the left, with a positive quotient. -/
theorem exists_garside_eq_σ_mul (i : Fin (n - 1)) :
    ∃ r ∈ positiveSubmonoid n, garside n = GroupOn.σ i * r := by
  obtain ⟨r, hr, h⟩ := (artinFamily_adjacent n).halfTwist_eq_mul (i := i.val) (k := n - 1)
    i.isLt le_rfl
  rw [genSubmonoid_adjacent] at hr
  rw [← garside_eq_halfTwist, adjacent_eq] at h
  exact ⟨r, hr, h⟩

/-- Every generator divides the Garside element on the right, with a positive quotient. -/
theorem exists_garside_eq_mul_σ (i : Fin (n - 1)) :
    ∃ l ∈ positiveSubmonoid n, garside n = l * GroupOn.σ i := by
  obtain ⟨l, hl, h⟩ := (artinFamily_adjacent n).halfTwist_eq_mul' (i := i.val) (k := n - 1)
    i.isLt le_rfl
  rw [genSubmonoid_adjacent] at hl
  rw [← garside_eq_halfTwist, adjacent_eq] at h
  exact ⟨l, hl, h⟩

end CatLib.ArtinBraid
