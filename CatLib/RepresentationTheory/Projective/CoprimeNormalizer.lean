/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:08:58 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.ElementaryReduction
public import CatLib.RepresentationTheory.Projective.WeightCommutingPair
public import CatLib.RepresentationTheory.Projective.WeightSupplement

/-! # The coprime normalizer theorem for groups of central type

Howlett–Isaacs, §§3, 6 and 7. The elementary two-section is treated
by lifting pairs of commuting automorphisms to commuting implementers.
This proves the normalizer result without assuming the classification
of finite simple groups. For solvability the remaining input is exactly
the prime theorem of §2.
-/

@[expose] public section
namespace CatLib
open Subgroup ProjectiveRep
open scoped commutatorElement

universe u v
variable {k : Type u} [Field k]

namespace ProjectiveRep.CoprimeWeight

variable {E : Type v} [Group E] [Finite E] {G A K P : Subgroup E} {χ : E → kˣ} {p : ℕ}
    (d : CoprimeWeight G A K P χ p)

include d

/-- The case of a symplectic elementary abelian 2-section with zero
common fixed space. No splitting field assumption is needed here. -/
theorem elementary_normalizer (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (fixed : K ⊓ (G ⊓ normalizer (P : Set E)) = A) (exp : ∀ b ∈ K, b^2 ∈ A) :
    NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ := by
  have : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  obtain ⟨D, _, _, _, _, ⟨M⟩⟩ := d.weight.exists_model
  intro x hx reg
  obtain ⟨u, impl⟩ := M.exists_implementer d.ak d.kg full d.order hx.1 (d.normal hx.1)
  refine M.mem_of_commuting_implementer d.ak d.kg inf_le_left d.normal fixed ?_
    d.ramified d.order hx reg impl ?_
  · intro g hg
    exact OrthogonalNormalizer.factor_normalizer le_rfl d.kg d.pg d.weight.normal d.normal
      d.normal d.inter pp d.coprime (show g ∈ G ⊓ normalizer ((K ⊔ P : Subgroup E) : Set E)
        from ⟨hg,d.product hg⟩)
  · intro y hy comm
    exact M.commute_implementer d.weight d.order d.ap d.pg pp hx hy comm d.ak d.kg ab full
      d.inter d.coprime fixed exp d.normal impl

/-- Full ramification passes to the normalizer of the p-group. -/
theorem normalizer_ramified [IsAlgClosed k] :
    NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ := by
  by_contra no
  obtain ⟨J,U,M,Q,ψ,e,_,_,bad,_,_,ab,full,fixed,exp,_⟩ := d.exists_elementary_failure no
  exact bad (e.elementary_normalizer ab full fixed exp)

end ProjectiveRep.CoprimeWeight

namespace IsCentralType

theorem elementary_two : ElementaryTwoNormalizers.{u,v} k := by
  intro E _ _ G A K P χ p d _ _ ab full fixed exp
  exact d.elementary_normalizer ab full fixed exp

variable [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

/-- The coprime normalizer step of Howlett–Isaacs 6.1. -/
theorem normalizer_of_coprime (h : IsCentralType k G)
    {p : ℕ} [Fact p.Prime] (K P : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [(K ⊔ P).Normal] (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P) :
    IsCentralType k (normalizer (P : Set G)) := by
  by_contra fail
  obtain ⟨E, _, _, A, L, T, χ, d, _, no⟩ := h.exists_weight_failure K P cop pp fail
  exact no d.normalizer_ramified

/-- Howlett–Isaacs 7.3, Step 1. -/
theorem MinimalCounterexample.radical_nilpotent (m : MinimalCounterexample k G) :
    Group.IsNilpotent (solvableRadical G) := by
  by_contra nn
  obtain ⟨p,K,P,prime,_,_,cop,pp,_,_,_,_,_,fail⟩ := m.failed_normalizer nn
  have : Fact p.Prime := ⟨prime⟩
  exact fail (m.central.normalizer_of_coprime K P cop pp)

/-- Howlett–Isaacs 7.3, using only the prime theorem for simple groups. -/
theorem isSolvable_of_prime_theorem (h : IsCentralType k G)
    (prime : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G :=
  h.isSolvable_of_elementary_two elementary_two prime

end IsCentralType
end CatLib
