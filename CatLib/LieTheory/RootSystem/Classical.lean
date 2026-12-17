/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Pi

/-! # Coordinate roots of the classical matrix Lie algebras -/

@[expose] public section

namespace CatLib.LieTheory

/-- On a coordinate root system of type A with three distinct indices `a,b,c`, no
permutation `σ` acts as negation on every root `eᵢ - eⱼ`. Indeed it would have to
exchange `a` with both `b` and `c`. -/
theorem typeA_negation_not_permutation {ι : Type*} [DecidableEq ι]
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : Equiv.Perm ι) :
    ¬ ∀ i j : ι, i ≠ j →
      (Pi.single (σ i) (1 : ℤ) - Pi.single (σ j) 1 : ι → ℤ) =
        -(Pi.single i 1 - Pi.single j 1) := by
  intro h
  have exchange (j : ι) (hj : a ≠ j) : σ a = j := by
    have he := congrFun (h a j hj) (σ a)
    by_contra hne
    simp [Pi.single_apply, σ.injective.ne hj, hne] at he
    split at he <;> omega
  exact hbc ((exchange b hab).symm.trans (exchange c hac))

/-- Index a pair of coordinates `i < j < n` by choosing the larger coordinate first. -/
abbrev IncreasingPair (n : ℕ) := (j : Fin n) × Fin j.val

/-- The earlier coordinate of the pair `p`, as an index among all `n` coordinates. -/
abbrev IncreasingPair.first {n : ℕ} (p : IncreasingPair n) : Fin n :=
  ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩

/-- The weight `eᵢ + c eⱼ` for an increasing coordinate pair `p = (j,i)`.
The choices `c = -1, 1` give the two sorts of two-coordinate positive roots. -/
def pairWeight {n : ℕ} (c : ℤ) (p : IncreasingPair n) : Fin n → ℤ :=
  Pi.single p.first 1 + Pi.single p.1 c

/-- The two summands index the positive type D roots `eᵢ−eⱼ` and `eᵢ+eⱼ`. -/
def positiveRootD {n : ℕ} : IncreasingPair n ⊕ IncreasingPair n → (Fin n → ℤ) :=
  Sum.elim (pairWeight (-1)) (pairWeight 1)

/-- Start with the type D roots and adjoin `a eᵢ` along each axis.
Use `a = 1` for B and `a = 2` for C. -/
def positiveRootBC {n : ℕ} (a : ℤ) :
    (IncreasingPair n ⊕ IncreasingPair n) ⊕ Fin n → (Fin n → ℤ) :=
  Sum.elim positiveRootD (fun i ↦ Pi.single i a)

/-- There are `n(n−1)/2` increasing pairs drawn from `n` coordinates. -/
theorem card_increasingPair (n : ℕ) : Fintype.card (IncreasingPair n) = n * (n - 1) / 2 := by
  simp only [IncreasingPair, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]

/-- Counting the two signs of the later coordinate gives `n(n−1)` positive-root
indices for type D in rank `n`. -/
theorem card_positiveRootIndicesD (n : ℕ) :
    Fintype.card (IncreasingPair n ⊕ IncreasingPair n) = n * (n - 1) := by
  simp only [Fintype.card_sum, IncreasingPair, Fintype.card_sigma, Fintype.card_fin]
  rw [← Nat.mul_two, Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id_mul_two]

/-- The additional `n` axial roots make `n²` positive-root indices for B and C. -/
theorem card_positiveRootIndicesBC (n : ℕ) :
    Fintype.card ((IncreasingPair n ⊕ IncreasingPair n) ⊕ Fin n) = n ^ 2 := by
  rw [Fintype.card_sum, card_positiveRootIndicesD, Fintype.card_fin, pow_two]
  cases n with
  | zero => rfl
  | succ n => exact (Nat.mul_succ (n + 1) n).symm

/-- The support of a two-coordinate weight records exactly the earlier and later
coordinates, provided that the later coefficient `c` is nonzero. -/
theorem support_pairWeight {n : ℕ} {c : ℤ} (hc : c ≠ 0) (p : IncreasingPair n) :
    Function.support (pairWeight c p) = {p.first, p.1} := by
  have hlt : p.first < p.1 := p.2.isLt
  ext k
  by_cases h₁ : k = p.first <;> by_cases h₂ : k = p.1 <;>
    simp_all [Function.mem_support, pairWeight]

/-- A two-coordinate root determines its increasing index pair and its second
coefficient. Ordering the coordinates rules out interchanging the two indices. -/
theorem pairWeight_eq_iff {n : ℕ} {c d : ℤ} (hc : c ≠ 0) (hd : d ≠ 0)
    {p q : IncreasingPair n} : pairWeight c p = pairWeight d q ↔ p = q ∧ c = d := by
  constructor
  · intro h
    have hs := congrArg Function.support h
    rw [support_pairWeight hc, support_pairWeight hd, Set.pair_eq_pair_iff] at hs
    have hp : p.first < p.1 := p.2.isLt
    have hq : q.first < q.1 := q.2.isLt
    obtain ⟨hfirst, hlast⟩ | ⟨hfirst, hlast⟩ := hs
    · have hpq : p = q := by
        obtain ⟨j, i⟩ := p
        obtain ⟨k, l⟩ := q
        cases hlast
        have : i = l := Fin.ext (congrArg (fun k : Fin n ↦ k.val) hfirst)
        cases this
        rfl
      subst q
      exact ⟨rfl, by simpa [pairWeight, Pi.single_apply, hp.ne, hp.ne'] using congrFun h p.1⟩
    · exact False.elim ((hfirst ▸ hlast ▸ hp).not_gt hq)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem positiveRootD_injective (n : ℕ) : Function.Injective (@positiveRootD n) := by
  rintro (p | p) (q | q) h <;> dsimp [positiveRootD] at h
  all_goals obtain ⟨rfl, hc⟩ := (pairWeight_eq_iff (by decide) (by decide)).mp h
  all_goals first | rfl | exact False.elim (by contradiction)

/-- A type-D root has two nonzero coordinates; an axial root has at most one. -/
private theorem pairWeight_ne_single {n : ℕ} {c : ℤ} (hc : c ≠ 0)
    (p : IncreasingPair n) (i : Fin n) (a : ℤ) : pairWeight c p ≠ Pi.single i a := by
  intro h
  have hp : p.first < p.1 := p.2.isLt
  by_cases hi : i = p.first
  · subst i
    simpa [pairWeight, Pi.single_apply, hp.ne, hp.ne', hc] using congrFun h p.1
  · simpa [pairWeight, Pi.single_apply, hp.ne, hp.ne', hi, Ne.symm hi] using congrFun h p.first

private theorem positiveRootBC_injective (n : ℕ) {a : ℤ} (ha : a ≠ 0) :
    Function.Injective (@positiveRootBC n a) := by
  rintro (p | i) (q | j) h
  · exact congrArg Sum.inl (positiveRootD_injective n h)
  · cases p <;> exact False.elim (pairWeight_ne_single (by decide) _ _ _ h)
  · cases q <;> exact False.elim (pairWeight_ne_single (by decide) _ _ _ h.symm)
  · by_contra hne
    have hij : i ≠ j := fun heq ↦ hne (heq ▸ rfl)
    have : a = 0 := by simpa [positiveRootBC, Pi.single_apply, hij, Ne.symm hij] using congrFun h i
    exact ha this

/-- Counting the distinct vectors `eᵢ−eⱼ` for `i < j` in `n+1` coordinates
gives the number of positive roots of Aₙ. -/
theorem ncard_positiveRootsA (n : ℕ) :
    (Set.range (@pairWeight (n+1) (-1))).ncard = (n+1) * n / 2 := by
  have hinj : Function.Injective (@pairWeight (n+1) (-1)) :=
    fun _ _ h ↦ ((pairWeight_eq_iff (by decide) (by decide)).mp h).1
  simpa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] using card_increasingPair (n+1)

/-- The positive roots of Dₙ are `n(n−1)` distinct coordinate vectors. -/
theorem ncard_positiveRootsD (n : ℕ) :
    (Set.range (@positiveRootD n)).ncard = n * (n-1) := by
  rw [Set.ncard_range_of_injective (positiveRootD_injective n), Nat.card_eq_fintype_card,
    card_positiveRootIndicesD]

/-- The coordinate lists for Bₙ (`a = 1`) and Cₙ (`a = 2`) each contain
`n²` distinct vectors. Any nonzero axial coefficient `a` gives this count. -/
theorem ncard_positiveRootsBC (n : ℕ) {a : ℤ} (ha : a ≠ 0) :
    (Set.range (@positiveRootBC n a)).ncard = n ^ 2 := by
  rw [Set.ncard_range_of_injective (positiveRootBC_injective n ha), Nat.card_eq_fintype_card,
    card_positiveRootIndicesBC]

variable {R ι : Type*} [CommRing R] [DecidableEq ι]
/-- The reflection with root `eᵢ − eⱼ` and coroot `x ↦ xᵢ − xⱼ` swaps coordinates.
For `i = j` the formula specializes to the identity. -/
theorem reflection_difference_coordinates (i j : ι) (x : ι → R) :
    Module.preReflection (Pi.single i 1 - Pi.single j 1)
      ((LinearMap.proj i : (ι → R) →ₗ[R] R) - LinearMap.proj j) x = x ∘ Equiv.swap i j := by
  ext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp_all [Module.preReflection_apply, Equiv.swap_apply_def]

/-- The axial root `eᵢ` with coroot `x ↦ 2 * xᵢ` flips coordinate `i` and fixes the rest. -/
theorem reflection_axial_coordinates (i : ι) (x : ι → R) :
    Module.preReflection (Pi.single i 1) (2 • (LinearMap.proj i : (ι → R) →ₗ[R] R)) x =
      Function.update x i (-x i) := by
  ext k
  by_cases hi : k = i <;> simp_all [Module.preReflection_apply, Function.update]
  ring

/-- The reflection with root `eᵢ + eⱼ` and coroot `x ↦ xᵢ + xⱼ` exchanges and
negates the two coordinates (Kirillov, Appendix A.4). -/
theorem reflection_sum_coordinates (i j : ι) (hij : i ≠ j) (x : ι → R) :
    Module.preReflection (Pi.single i 1 + Pi.single j 1)
      ((LinearMap.proj i : (ι → R) →ₗ[R] R) + LinearMap.proj j) x =
      Function.update (Function.update x i (-x j)) j (-x i) := by
  ext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp_all [Module.preReflection_apply, Function.update]
end CatLib.LieTheory
