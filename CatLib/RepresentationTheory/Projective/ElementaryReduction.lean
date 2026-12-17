/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:48:49 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ElementaryFailure
public import CatLib.RepresentationTheory.Projective.FullyRamifiedReduction

/-! # Reduction of the character correspondence to the elementary 2-case

Only odd p acting on an elementary abelian 2-group can survive the
two descents. In particular the normalizer theorem holds whenever
the nilpotent p′-group has order not divisible by four, without any
solvability assumption on the ambient group.
-/

@[expose] public section
namespace CatLib
open Subgroup ProjectiveRep

universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace ProjectiveRep.CoprimeWeight
variable {E : Type w} [Group E] [Finite E] {G A K P : Subgroup E} {χ : E → kˣ} {p : ℕ}

/-- A failure has a nontrivial elementary abelian 2-section of
square order. No nonidentity coset in it is fixed by P. -/
theorem exists_elementary_failure (d : CoprimeWeight G A K P χ p)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ (D U L T : Subgroup E) (ψ : E → kˣ), CoprimeWeight D U L T ψ p ∧ A ≤ U ∧ L ≤ K ∧
      ¬ NoRegularCosets (D ⊓ normalizer (T : Set E)) U ψ ∧ U < L ∧ p ≠ 2 ∧
      ⁅L,L⁆ ≤ U ∧ NoRegularCosets L U ψ ∧ L ⊓ (D ⊓ normalizer (T : Set E)) = U ∧
      (∀ x ∈ L, x ^ 2 ∈ U) ∧ ∃ n : ℕ, U.relIndex L = 2 ^ (2*(n+1)) := by
  obtain ⟨D, U, L, T, ψ, e, au, lk, bad, lt, min⟩ := d.exists_minimal_failure fail
  obtain ⟨comm, full, fix, exp, n, card⟩ := e.elementary_full bad min
  cases n with
  | zero => exact (lt.not_ge (relIndex_eq_one.mp (by simpa using card))).elim
  | succ n =>
    have odd : p ≠ 2 := by
      intro eq
      apply e.coprime
      rw [card, eq]
      exact dvd_pow_self 2 (by omega)
    exact ⟨D, U, L, T, ψ, e, au, lk, bad, lt, odd, comm, full, fix, exp, n, card⟩

/-- The remaining 2-section forces four to divide the original index. -/
theorem four_dvd_of_failure (d : CoprimeWeight G A K P χ p)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    4 ∣ A.relIndex K := by
  obtain ⟨D,U,L,T,ψ,e,au,lk,_,_,_,_,_,_,_,n,eq⟩ := d.exists_elementary_failure fail
  rw [← relIndex_mul_relIndex A L K (au.trans e.ak) lk,
    ← relIndex_mul_relIndex A U L au e.ak, eq, mul_add, mul_one, pow_add]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left (2^2) _) _) _

end ProjectiveRep.CoprimeWeight

namespace IsCentralType

/-- Unconditional local consequence of Howlett–Isaacs 6.1. This
includes every p = 2 case, since K then has odd order. -/
theorem normalizer_of_not_four_dvd {G : Type v} [Group G] [Finite G] (h : IsCentralType k G)
    {p : ℕ} [Fact p.Prime] (K P : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [(K ⊔ P).Normal] (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P)
    (small : ¬ 4 ∣ Nat.card K) : IsCentralType k (normalizer (P : Set G)) := by
  by_contra fail
  obtain ⟨E, _, _, A, L, T, χ, d, eq, no⟩ := h.exists_weight_failure K P cop pp fail
  exact small (eq ▸ d.four_dvd_of_failure no)

/-- The elementary 2-section case of the character correspondence.
Here P/A acts on the symplectic space K/A with trivial fixed space. -/
def ElementaryTwoNormalizers (k : Type u) [Field k] : Prop :=
  ∀ (E : Type w) [Group E] [Finite E] (G A K P : Subgroup E) (χ : E → kˣ) (p : ℕ),
    CoprimeWeight G A K P χ p → A < K → p ≠ 2 → ⁅K,K⁆ ≤ A → NoRegularCosets K A χ →
    K ⊓ (G ⊓ normalizer (P : Set E)) = A → (∀ x ∈ K, x ^ 2 ∈ A) →
    NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ

/-- From elementary 2-sections to the entire normalizer problem. -/
theorem normalizers_of_elementary_two (two : ElementaryTwoNormalizers.{u, max u v} k) :
    HasCentralTypeNormalizers.{u, v} k := by
  intro D _ _ central p K P prime _ _ cop pp _ _ _
  have : Fact p.Prime := ⟨prime⟩
  by_contra fail
  obtain ⟨E, _, _, A, L, T, χ, d, _, no⟩ := central.exists_weight_failure K P cop pp fail
  obtain ⟨J,U,M,Q,ψ,e,_,_,bad,lt,odd,comm,full,fix,exp,_⟩ := d.exists_elementary_failure no
  exact bad (two E J U M Q ψ p e lt odd comm full fix exp)

/-- The conditional deduction used in `CoprimeNormalizer`. -/
theorem isSolvable_of_elementary_two {G : Type v} [Group G] [Finite G]
    (h : IsCentralType k G) (two : ElementaryTwoNormalizers.{u, max u v} k)
    (prime : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G := h.isSolvable_of_normalizers (normalizers_of_elementary_two two) prime

end IsCentralType
end CatLib
