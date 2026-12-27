/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Braid/PureGenerators, Braid/Pure, Lemmas/Braid/Pure, Braid/Stabilisation, Lemmas/Braid/Stabilisation, Lemmas/Braid/PureStabilisation, Braid/PureForget.
-/
module

public import CatLib.BraidGroup.Garside.Invariants
public import CatLib.BraidGroup.Band.Basic
public import CatLib.FusionCategory.Frobenius.PureBraid
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section

/-! # Pure braids and the inclusion adding a straight final strand

A pure braid is an element of the existing endpoint permutation kernel.
Its standard two-strand generators are the squares of the BKL bands.
-/

namespace CatLib.ArtinBraid

namespace Pure

/-- The pure braid `A s t` on `n` strands, for two strands `s` and `t`. For `s < t` it is
`(σ (t - 1) * ⋯ * σ (s + 1)) * σ s ^ 2 * (σ (t - 1) * ⋯ * σ (s + 1))⁻¹`, the square of the
source's band generator `σ_{s,t}`: the strands `s` and `t` make one full twist around each
other.  And `A t s = A s t`.

See more: birman-brendle-braids-survey p.5
Convention: strands are numbered from 0, so `A s t` is the source's A_{s+1,t+1}; on the diagonal, where the source defines nothing, `A s s = 1`. -/
def A {n : ℕ} (s t : Fin n) : GroupOn n :=
  band s t ^ 2
end Pure
end CatLib.ArtinBraid

namespace CatLib.ArtinBraid
namespace Pure
open GroupOn
variable {n : ℕ}

theorem mem_iff {β : GroupOn n} : β ∈ (endpointPerm n).ker ↔ endpointPerm n β = 1 := Iff.rfl

theorem σ_sq_mem (i : Fin (n - 1)) : σ i ^ 2 ∈ (endpointPerm n).ker :=
  squares_le n (Subgroup.subset_normalClosure ⟨i, rfl⟩)

theorem σ_not_mem (i : Fin (n - 1)) : σ i ∉ (endpointPerm n).ker := by
  intro h
  have e := endpointPerm_σ_apply_left i
  rw [mem_iff.mp h, Equiv.Perm.one_apply] at e
  exact Nat.succ_ne_self _ (congrArg Fin.val e.symm)

theorem A_eq_band_sq (s t : Fin n) : A s t = band s t ^ 2 := rfl

theorem A_symm (s t : Fin n) : A s t = A t s := congrArg (· ^ 2) (band_comm s t)

@[simp] theorem A_self (s : Fin n) : A s s = 1 := by
  rw [A, band_self, one_pow]

theorem A_adjacent (i : Fin (n - 1)) :
    A (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ = σ i ^ 2 := by
  rw [A_symm, A, band_succ i]

theorem A_succ_right {s t : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    A s ⟨t.val + 1, ht⟩ = σ ⟨t.val, by omega⟩ * A s t * (σ ⟨t.val, by omega⟩)⁻¹ := by
  rw [A_symm, A_symm s t, A, A, band_succ_left h ht, conj_pow]

/-- An induction principle for the braids `A s t` with `s < t`: a property that holds for the
squares `σ i ^ 2` and passes from `x = A s t` to `σ t * x * (σ t)⁻¹` holds for all of them. -/
theorem A_induction {C : Fin n → Fin n → GroupOn n → Prop}
    (adjacent : ∀ i : Fin (n - 1), C ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (σ i ^ 2))
    (succ : ∀ (s t : Fin n) (_ : s < t) (ht : t.val + 1 < n) (x : GroupOn n), C s t x →
      C s ⟨t.val + 1, ht⟩ (σ ⟨t.val, by omega⟩ * x * (σ ⟨t.val, by omega⟩)⁻¹))
    {s t : Fin n} (h : s < t) : C s t (A s t) := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  have hst : s < t := h
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d + 1 := ⟨t - s - 1, by omega⟩
  clear h hst
  induction d with
  | zero =>
    have h1 := A_adjacent (n := n) ⟨s, by omega⟩
    simp only at h1
    rw [h1]
    exact adjacent ⟨s, by omega⟩
  | succ d ih =>
    have hlt : (⟨s, hs⟩ : Fin n) < ⟨s + d + 1, by omega⟩ := by simp [Fin.lt_def]
    have h2 := A_succ_right hlt (show s + d + 1 + 1 < n by omega)
    simp only at h2
    change C ⟨s, hs⟩ ⟨s + d + 1 + 1, ht⟩ (A ⟨s, hs⟩ ⟨s + d + 1 + 1, ht⟩)
    rw [h2]
    exact succ _ _ hlt _ _ (ih (by omega))

/-- The squares of the band generators are pure. -/
theorem A_mem (s t : Fin n) : A s t ∈ (endpointPerm n).ker := by
  wlog h : s < t generalizing s t
  · rcases eq_or_lt_of_le (not_lt.mp h) with rfl | h'
    · rw [A_self]; exact one_mem _
    rw [A_symm]
    exact this t s h'
  refine A_induction (C := fun _ _ x => x ∈ (endpointPerm n).ker) σ_sq_mem ?_ h
  intro _ _ _ _ x hx
  rw [mem_iff, map_mul, map_mul, map_inv, mem_iff.mp hx, mul_one, mul_inv_cancel]

/-- The exponent sum of `A s t` is `2` when the two strands are distinct. -/
theorem writhe_A {s t : Fin n} (h : s ≠ t) :
    writhe n (A s t) = Multiplicative.ofAdd 2 := by
  wlog hst : s < t generalizing s t
  · rw [A_symm]
    exact this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hst) (Ne.symm h))
  refine A_induction (C := fun _ _ x => writhe n x = Multiplicative.ofAdd 2) ?_ ?_ hst
  · intro i
    rw [map_pow, writhe_σ]
    rfl
  intro _ _ _ _ x hx
  rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left, hx]

/-- The braid `A s t` is not trivial when the two strands are distinct. -/
theorem A_ne_one {s t : Fin n} (h : s ≠ t) : A s t ≠ 1 := by
  intro h1
  have h2 := writhe_A h
  rw [h1, map_one] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- The pure braid group has index `n!` in the braid group. -/
theorem index_eq (n : ℕ) : ((endpointPerm n).ker).index = n.factorial :=
  by rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (endpointPerm_surjective n),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Two braids have the same permutation if and only if they lie in the same left coset of the
pure braid group. -/
theorem inv_mul_mem_iff {β γ : GroupOn n} :
    β⁻¹ * γ ∈ (endpointPerm n).ker ↔ endpointPerm n β = endpointPerm n γ := by
  rw [mem_iff, map_mul, map_inv, inv_mul_eq_one]

/-- The pure braid group is the whole braid group when there is at most one strand. -/
theorem eq_top_of_le_one (h : n ≤ 1) : (endpointPerm n).ker = ⊤ := by
  have : Subsingleton (Equiv.Perm (Fin n)) := by
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 h
    infer_instance
  exact top_unique fun β _ => mem_iff.2 (Subsingleton.elim _ _)

end Pure

end CatLib.ArtinBraid

namespace CatLib.ArtinBraid
namespace GroupOn

/-- Include a braid by adding the last strand, using the interval inclusion. -/
noncomputable abbrev inclSucc (n : ℕ) : GroupOn n →* GroupOn (n + 1) :=
  CatLib.ArtinBraid.insert (n + 1) 0 n

end GroupOn
end CatLib.ArtinBraid

/-!
# Lemmas on stabilisation and Markov moves

The values of the inclusion `B_n → B_{n+1}` on generators and its effect on the exponent sum,
the three kinds of Markov moves as introduction rules, the fact that Markov equivalence is an
equivalence relation, and the principle by which a quantity that the moves do not change is
constant on Markov classes (`CatLib.ArtinBraid.MarkovEquiv.eq_of_invariant`).
-/

namespace CatLib.ArtinBraid

namespace GroupOn

/-- The inclusion `B_n → B_{n+1}` sends a generator to the generator with the same index. -/
@[simp]
theorem inclSucc_σ (n : ℕ) (i : Fin (n - 1)) :
    inclSucc n (σ i) = σ (n := n + 1) ⟨i.val, by omega⟩ :=
  by
    rw [inclSucc, insert_generator (by omega), zero_add, adjacent_of_lt (by omega)]

/-- The inclusion `B_{m+1} → B_{m+2}` on generators, with indices in `Fin m` and `Fin (m + 1)`. -/
theorem inclSucc_σ_castSucc (m : ℕ) (i : Fin m) :
    inclSucc (m + 1) (σ (n := m + 1) i) = σ (n := m + 2) i.castSucc :=
  inclSucc_σ (m + 1) i

/-- The inclusion `B_n → B_{n+1}` does not change the exponent sum. -/
@[simp]
theorem writhe_inclSucc (n : ℕ) (β : GroupOn n) :
    writhe (n + 1) (inclSucc n β) = writhe n β := by
  have h : (writhe (n + 1)).comp (inclSucc n) = writhe n := by
    apply hom_ext
    intro i
    simp [writhe_σ]
  exact DFunLike.congr_fun h β

end GroupOn
end CatLib.ArtinBraid

/-!
# Stabilisation and pure braids

The permutation of a braid to which a straight last strand has been added, and the fact that
this operation takes pure braids to pure braids.
-/

namespace CatLib.ArtinBraid

namespace GroupOn

/-- The permutation of a braid to which a straight last strand has been added moves the first
`n` points as the permutation of the original braid does. -/
theorem endpointPerm_inclSucc_castSucc (n : ℕ) (β : GroupOn n) (k : Fin n) :
    endpointPerm (n + 1) (inclSucc n β) k.castSucc = (endpointPerm n β k).castSucc := by
  have hβ : β ∈ Subgroup.closure (Set.range (σ (n := n))) := by
    rw [closure_range_σ]; trivial
  induction hβ using Subgroup.closure_induction generalizing k with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [inclSucc_σ, endpointPerm_σ_eq_swap, endpointPerm_σ_eq_swap]
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> simp_all
  | one => simp
  | mul x y _ _ hx hy => simp [map_mul, Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hx, ← Equiv.Perm.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Equiv.Perm.one_apply]

/-- The permutation of a braid to which a straight last strand has been added fixes the last
point. -/
theorem endpointPerm_inclSucc_last (n : ℕ) (β : GroupOn n) :
    endpointPerm (n + 1) (inclSucc n β) (Fin.last n) = Fin.last n := by
  by_contra h
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 h
  have h1 := endpointPerm_inclSucc_castSucc n β ((endpointPerm n β)⁻¹ k)
  have h2 : endpointPerm n β ((endpointPerm n β)⁻¹ k) = k := by simp
  rw [h2, hk] at h1
  exact (Fin.castSucc_lt_last _).ne ((endpointPerm (n + 1) (inclSucc n β)).injective h1)

end GroupOn

namespace Pure

open GroupOn

/-- Adding a straight last strand to a pure braid gives a pure braid. -/
theorem inclSucc_mem {n : ℕ} {β : GroupOn n} (h : β ∈ (endpointPerm n).ker) :
    inclSucc n β ∈ (endpointPerm (n + 1)).ker := by
  rw [mem_iff] at h ⊢
  ext x
  induction x using Fin.lastCases with
  | last => rw [endpointPerm_inclSucc_last]; rfl
  | cast k => rw [endpointPerm_inclSucc_castSucc, h]; rfl

/-- A braid is pure as soon as the braid obtained by adding a straight last strand is pure. -/
theorem mem_of_inclSucc_mem {n : ℕ} {β : GroupOn n}
    (h : inclSucc n β ∈ (endpointPerm (n + 1)).ker) : β ∈ (endpointPerm n).ker := by
  rw [mem_iff] at h ⊢
  ext k
  have h1 := endpointPerm_inclSucc_castSucc n β k
  rw [h] at h1
  exact congrArg Fin.val (Fin.castSucc_injective n h1).symm

end Pure

end CatLib.ArtinBraid

/-!
# Adding a strand to a pure braid

A pure braid on `n` strands becomes a pure braid on `n + 1` strands when one straight strand is
added after the last strand.

## Main definitions

* `CatLib.ArtinBraid.Pure.inclSucc n`: the inclusion of `P_n` into `P_{n+1}`.
-/

namespace CatLib.ArtinBraid

namespace Pure

/-- The inclusion of the pure braid group on `n` strands into the pure braid group on `n + 1`
strands that adds one straight strand after the last strand: the restriction of
`GroupOn.inclSucc n` to pure braids, whose values are pure braids again.

See more: cdm-vassiliev-book p.361
See more: birman-brendle-braids-survey p.5
Convention: the new strand is the last one, the rightmost strand of the sources. -/
def inclSucc (n : ℕ) : ↥((endpointPerm n).ker) →* ↥((endpointPerm (n + 1)).ker) :=
  ((GroupOn.inclSucc n).comp ((endpointPerm n).ker).subtype).codRestrict ((endpointPerm (n + 1)).ker)
    fun x => inclSucc_mem x.2

end Pure

end CatLib.ArtinBraid

namespace CatLib.ArtinBraid

theorem subsingleton_of_le_one {n : ℕ} (h : n ≤ 1) : Subsingleton (GroupOn n) := by
  have e (x : GroupOn n) : x = 1 := by
    induction x using induction with
    | one => rfl
    | gen i => have := i.isLt; omega
    | mul x y hx hy => rw [hx, hy, one_mul]
    | inv x hx => rw [hx, inv_one]
  exact ⟨fun x y => (e x).trans (e y).symm⟩

end CatLib.ArtinBraid
