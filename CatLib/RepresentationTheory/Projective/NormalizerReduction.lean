/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:17:13 +08:00
-/
module

public import CatLib.GroupTheory.NilpotentComplement
public import CatLib.GroupTheory.NilpotentLayer
public import CatLib.RepresentationTheory.Projective.NormalizerFixed
public import CatLib.RepresentationTheory.Projective.HowlettIsaacs

/-! # Reduction of the radical step to a Sylow normalizer

Howlett–Isaacs 6.1 first chooses a nilpotent normal subgroup F of the
radical with a nonnilpotent extension M by a p-group. We use a maximal
such F, so the Fitting subgroup theorem is unnecessary. A normal
p′-complement K and a Sylow p-subgroup P of M give the proper
supplement H = N(P). The module `CoprimeNormalizer` proves that H is
of central type. Here we reduce the radical argument to the
case where P acts nontrivially on K but fixes its center pointwise.
-/

@[expose] public section
namespace CatLib.IsCentralType
open Subgroup

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

namespace MinimalCounterexample

/-- A counterexample to the nilpotence step would necessarily
violate the coprime character correspondence at a proper normalizer. -/
theorem failed_normalizer (m : MinimalCounterexample k G)
    (nn : ¬ Group.IsNilpotent (solvableRadical G)) :
    ∃ (p : ℕ) (K P : Subgroup G), p.Prime ∧ K.Normal ∧ Group.IsNilpotent K ∧
      (¬ p ∣ Nat.card K) ∧ IsPGroup p P ∧ (K ⊔ P).Normal ∧
      K ⊔ P ≤ solvableRadical G ∧
      K ⊓ centralizer (K : Set G) ≤ K ⊓ centralizer (P : Set G) ∧
      K ⊓ centralizer (P : Set G) < K ∧
      normalizer (P : Set G) ⊔ K = ⊤ ∧ ¬ IsCentralType k (normalizer (P : Set G)) := by
  obtain ⟨M, F, p, n, normal, _, sub, le, _, notnil, prime, size⟩ :=
    exists_nonnilpotent_layer (solvableRadical G) nn
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨K, P, _, _, cop, pp, eq, nonnormal⟩ :=
    exists_normal_nilpotent_complement M F le notnil size
  have nprod : (K ⊔ P).Normal := eq.symm ▸ normal
  have inside : K ⊔ P ≤ solvableRadical G := eq.le.trans sub
  have full := normalizer_sup_complement cop pp
  have proper : normalizer (P : Set G) ≠ ⊤ := fun e => nonnormal (normalizer_eq_top_iff.mp e)
  have fixed := m.center_le_fixed cop pp (le_sup_right.trans inside)
  rw [normalizer_inf_complement cop pp] at fixed
  refine ⟨p, K, P, prime, inferInstance, inferInstance, cop, pp, nprod, inside, fixed,
    lt_of_le_of_ne inf_le_left ?_, full, m.not_centralType_supplement _ proper ?_⟩
  · intro e
    have h := (inf_eq_left.mp e).trans
      (centralizer_le_normalizer _)
    rw [sup_of_le_left h] at full
    exact proper full
  · exact top_unique (full.ge.trans (sup_le_sup_left (le_sup_left.trans inside) _))

end MinimalCounterexample

/-- The local normalizer input, restricted to the case of a
nontrivial action fixing the center of a nilpotent p′-group. -/
def HasCentralTypeNormalizers (k : Type u) [Field k] : Prop :=
  ∀ (D : Type v) [Group D] [Finite D], IsCentralType k D →
    ∀ (p : ℕ) (K P : Subgroup D), p.Prime → K.Normal → Group.IsNilpotent K →
      (¬ p ∣ Nat.card K) → IsPGroup p P → (K ⊔ P).Normal →
      K ⊓ centralizer (K : Set D) ≤ K ⊓ centralizer (P : Set D) →
      K ⊓ centralizer (P : Set D) < K → IsCentralType k (normalizer (P : Set D))

/-- Solvability from the local normalizer assertion and the prime
theorem for simple groups. Both are explicit hypotheses. -/
theorem isSolvable_of_normalizers (h : IsCentralType k G)
    (norm : HasCentralTypeNormalizers.{u, v} k)
    (prime : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → HasHowlettIsaacsPrime.{max u v} S) :
    Group.IsSolvable G := by
  by_contra ns
  obtain ⟨D, _, _, m⟩ := h.exists_minimal_counterexample ns
  by_cases nil : Group.IsNilpotent (solvableRadical D)
  · obtain ⟨S, _, nonab, fail⟩ := m.exceptional_component
    exact fail (prime S nonab)
  obtain ⟨p, K, P, pr, nk, kn, cop, pp, prod, _, fix, proper, _, fail⟩ := m.failed_normalizer nil
  exact fail (norm D m.central p K P pr nk kn cop pp prod fix proper)

end CatLib.IsCentralType