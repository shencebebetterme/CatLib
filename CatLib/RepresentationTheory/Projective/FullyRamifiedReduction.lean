/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:33:33 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.NormalizerReduction
public import CatLib.RepresentationTheory.Projective.SquarefreeNormalizer

/-! # The fully ramified case of the Howlett–Isaacs reduction

Combine the character descent in §3 with the Sylow normalizer in §6
and the final argument of §7. All prime and character hypotheses in
the last theorem are explicit.
-/

@[expose] public section
namespace CatLib.IsCentralType
open Subgroup ProjectiveRep

universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

/-- The normalizer assertion is restricted to configurations
in which every minimal central section above A is fully ramified. -/
def FullyRamifiedNormalizers (k : Type u) [Field k] : Prop :=
  ∀ (E : Type w) [Group E] [Finite E] (D A K P : Subgroup E) (χ : E → kˣ) (p : ℕ),
    CoprimeWeight D A K P χ p → A < K →
    (∀ B : Subgroup E, A < B → B ≤ K → D ≤ normalizer (B : Set E) → ⁅K,B⁆ ≤ A →
      (∀ C : Subgroup E, D ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C) →
      NoRegularCosets B A χ) →
    NoRegularCosets (D ⊓ normalizer (P : Set E)) A χ

variable (h : IsCentralType k G)
    {p : ℕ} [Fact p.Prime] (K P : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [(K ⊔ P).Normal] (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P)

include h cop pp in
/-- A normalizer obstruction lifts to a failure of the weight test,
with the order of K unchanged as a relative index. -/
theorem exists_weight_failure (fail : ¬ IsCentralType k (normalizer (P : Set G))) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : Finite E) (A L T : Subgroup E)
      (χ : E → kˣ), CoprimeWeight ⊤ A L T χ p ∧ A.relIndex L = Nat.card K ∧
        ¬ NoRegularCosets (⊤ ⊓ normalizer (T : Set E)) A χ := by
  obtain ⟨E, _, _, π, χ, sur, central, order, w, nr⟩ := h.exists_relative_lift
  refine ⟨E, _, inferInstance, π.ker, K.comap π, P.comap π, χ,
    coprimeWeight_preimage π sur central order w nr K P cop pp,
    ker_relIndex_preimage π sur K, ?_⟩
  rw [top_inf_eq, ← comap_normalizer_eq_of_surjective P sur]
  intro reg
  apply fail
  apply isCentralType_of_preimage π sur _ w reg
  intro zero
  obtain ⟨m, eq⟩ := (normalizer (P : Set G)).card_subgroup_dvd_card
  apply h.card_ne_zero_in_field
  rw [eq, Nat.cast_mul, zero, zero_mul]

include h cop pp in
/-- Unconditional squarefree case, with no solvability hypothesis. -/
theorem normalizer_of_squarefree (sq : Squarefree (Nat.card K)) :
    IsCentralType k (normalizer (P : Set G)) := by
  by_contra fail
  obtain ⟨E, _, _, A, L, T, χ, d, eq, no⟩ := h.exists_weight_failure K P cop pp fail
  exact no (d.of_squarefree (eq.symm ▸ sq))

/-- The fully ramified input suffices for the normalizer step. -/
theorem normalizers_of_fully_ramified
    (full : FullyRamifiedNormalizers.{u, max u v} k) :
    HasCentralTypeNormalizers.{u, v} k := by
  intro D _ _ central q M R prime _ _ coprime group _ _ _
  have : Fact q.Prime := ⟨prime⟩
  by_contra fail
  obtain ⟨E, _, _, A, L, T, χ, d, _, no⟩ := central.exists_weight_failure M R coprime group fail
  obtain ⟨J, U, N, Q, ψ, e, _, _, bad, lt, ram⟩ := d.exists_fully_ramified_failure no
  exact bad (full E J U N Q ψ q e lt ram)

include h in
/-- Theorem 7.12.23 conditional on the local character and simple
group statements. -/
theorem isSolvable_of_fully_ramified
    (full : FullyRamifiedNormalizers.{u, max u v} k)
    (prime : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G :=
  h.isSolvable_of_normalizers (normalizers_of_fully_ramified full) prime

end CatLib.IsCentralType
