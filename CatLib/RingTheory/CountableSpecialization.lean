module

public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Specialization of countably generated algebras

Over an uncountable algebraically closed field `k`, a countably generated
commutative algebra has a `k`-point away from any nonnilpotent element.
The dimension argument uses independence of `1/(t-a)` for transcendental `t`.
See also the Stacks Project, Tag 00FV, for the finite type Nullstellensatz.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Cardinal Submodule

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The monomials in a countable generating set span a space of at most
countable dimension, also for a noncommutative algebra. -/
theorem rank_le_aleph0_of_adjoin_eq_top {s : Set A} (hs : s.Countable)
    (gen : Algebra.adjoin k s = ⊤) : Module.rank k A ≤ ℵ₀ := by
  have h : (Submonoid.closure s : Set A).Countable := by
    rw [Submonoid.closure_eq_image_prod, ← Set.range_list_map_coe]
    let := hs.to_subtype
    exact (Set.countable_range _).image _
  have e := Algebra.adjoin_eq_span (R := k) (s := s)
  rw [gen, Algebra.top_toSubmodule] at e
  have bound := rank_span_le (R := k) (Submonoid.closure s : Set A)
  rw [← e, rank_top] at bound
  exact bound.trans h.le_aleph0

variable [Uncountable k]

/-- A countable-dimensional field extension of an uncountable field is algebraic. -/
theorem isAlgebraic_of_rank_le_aleph0 {E : Type*} [Field E] [Algebra k E]
    (h : Module.rank k E ≤ ℵ₀) : Algebra.IsAlgebraic k E := by
  constructor
  intro t
  by_contra ht
  have le := (Transcendental.linearIndependent_sub_inv ht).cardinal_lift_le_rank
  have contra := le.trans (Cardinal.lift_le.mpr h)
  simp at contra
  exact Cardinal.aleph0_lt_mk.not_ge contra

section Character
variable {R : Type*} [CommRing R] [Algebra k R] [IsAlgClosed k]

/-- The principal open `D(x)` contains a `k`-point if `x` is not nilpotent.
The generators may be a countably infinite set. -/
theorem exists_character_away {s : Set R} (hs : s.Countable)
    (gen : Algebra.adjoin k s = ⊤) {x : R} (hx : ¬ IsNilpotent x) :
    ∃ χ : R →ₐ[k] k, χ x ≠ 0 := by
  let B := Localization.Away x
  have : Nontrivial B := by
    rw [← not_subsingleton_iff_nontrivial, IsLocalization.subsingleton_iff (M := Submonoid.powers x)]
    exact hx
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let E := B ⧸ m
  let : Field E := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ k m
  let f := q.comp (IsScalarTower.toAlgHom k R B)
  have ne : f x ≠ 0 := (IsUnit.map q (IsLocalization.Away.algebraMap_isUnit x (S := B))).ne_zero
  have eq : Algebra.adjoin k (insert (f x)⁻¹ (f '' s)) = ⊤ := by
    let U := Algebra.adjoin k (insert (f x)⁻¹ (f '' s))
    have he : ∀ r, f r ∈ U := by
      have le : (Algebra.adjoin k s).map f ≤ U := by
        rw [AlgHom.map_adjoin]
        exact Algebra.adjoin_mono (Set.subset_insert _ _)
      rw [gen] at le
      exact fun r => le ⟨r, trivial, rfl⟩
    apply top_unique
    intro y _
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj x z
    have e : q z * (f x) ^ n = f a := by
      change q z * q (algebraMap R B x) ^ n = q (algebraMap R B a)
      rw [← map_pow, ← map_mul, h]
    have en : q z = f a * (f x)⁻¹ ^ n := by
      rw [← e, mul_assoc, ← mul_pow, mul_inv_cancel₀ ne, one_pow, mul_one]
    change q z ∈ U
    rw [en]
    exact U.mul_mem (he a) (U.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
  let := isAlgebraic_of_rank_le_aleph0
    (rank_le_aleph0_of_adjoin_eq_top ((hs.image f).insert _) eq)
  let g : E →ₐ[k] k := IsAlgClosed.lift
  exact ⟨g.comp f, (map_ne_zero_iff g g.injective).mpr ne⟩

end Character

/-- A commuting, countably generated operator algebra admits simultaneous
specialization keeping a prescribed nonnilpotent operator nonzero. The ambient
algebra `A` need not be commutative. -/
theorem exists_character_adjoin [IsAlgClosed k] {s : Set A} (hs : s.Countable)
    (hc : s.Pairwise Commute) (x : Algebra.adjoin k s) (hx : ¬ IsNilpotent (x : A)) :
    ∃ χ : Algebra.adjoin k s →ₐ[k] k, χ x ≠ 0 := by
  have := Algebra.isMulCommutative_adjoin k hc
  let : CommRing (Algebra.adjoin k s) :=
    { (inferInstance : Ring (Algebra.adjoin k s)) with
      mul_comm := mul_comm' }
  refine exists_character_away (hs.preimage Subtype.val_injective)
    Algebra.adjoin_adjoin_coe_preimage ?_
  exact fun h => hx (h.map (Algebra.adjoin k s).val)

end CatLib
