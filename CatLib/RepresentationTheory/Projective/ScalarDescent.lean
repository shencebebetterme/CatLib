/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:30:44 +08:00
-/
module

public import CatLib.GroupTheory.CoprimeSection
public import CatLib.RepresentationTheory.Projective.CoprimeWeight
public import CatLib.RepresentationTheory.Projective.WeightExtension
public import CatLib.RepresentationTheory.Projective.WeightFixed
public import CatLib.RepresentationTheory.Projective.WeightMoved
public import CatLib.RepresentationTheory.Projective.WeightPairing
public import CatLib.RepresentationTheory.Projective.WeightStabilizer

/-! # Scalar descent in the coprime normalizer problem

This is the linear character case of the correspondence in
Howlett–Isaacs §3. Work in a single ambient group E and choose a
counterexample minimizing the order of K/A. If the weight extends to
a central chief section B/A, choose an extension fixed by P and pass
to its inertia group. The fixed and moved cases both contradict
minimality. Consequently every such section in a minimal counterexample
must be fully ramified.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace CoprimeWeight

variable {K P : Subgroup E} {p : ℕ} [Finite E] (d : CoprimeWeight G A K P χ p)

include d

/-- Either behavior of P on B/A allows passage back from the
normalizer in inertia. -/
theorem of_inertia_normalizer (i : WeightInertia G A χ J B φ)
    (pj : P ≤ J) (bk : B ≤ K) (central : ⁅K,B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C)
    (reduced : NoRegularCosets (J ⊓ normalizer ((B ⊔ P : Subgroup E) : Set E)) B φ) :
    NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ := by
  let : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  rw [relative_frattini_normalizer d.ap pp d.index d.weight.normal i.le i.normal bk
    (sup_le i.upper.le pj)] at reduced
  rcases coprime_section_dichotomy i.sub bk d.kg d.ap d.pg d.weight.normal i.normal
      d.normal d.product d.inter central minimal with fixed | ⟨gen, inf⟩
  · exact i.fixed_noRegularCosets pj fixed d.ap pp d.index d.product d.kg (d.pg.trans d.normal)
      central d.ramified d.order reduced
  · exact i.moved_noRegularCosets inf_le_left inf_le_right pj gen inf reduced

variable [IsAlgClosed k]

/-- A failure above a section with trivial commutator pairing descends
to a failure with strictly smaller nilpotent quotient. -/
theorem scalar_descent (ab : A < B) (bk : B ≤ K) (normal : G ≤ normalizer (B : Set E))
    (central : ⁅K,B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C)
    (sym : ∀ x ∈ B, ∀ y ∈ B, χ ⁅x,y⁆ = 1)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ (J : Subgroup E) (φ : E → kˣ), CoprimeWeight J B (K ⊓ J) (B ⊔ P) φ p ∧
      B.relIndex (K ⊓ J) < A.relIndex K ∧
      ¬ NoRegularCosets (J ⊓ normalizer ((B ⊔ P : Subgroup E) : Set E)) B φ := by
  let : Fact p.Prime := ⟨d.prime⟩
  obtain ⟨n, pp⟩ := d.power
  have bg := bk.trans d.kg
  obtain ⟨ψ, mul, agree⟩ := d.weight.exists_extension ab.le bg
    ((commutator_mono_left bk).trans central) sym
  obtain ⟨J, φ, i, pj⟩ := d.weight.exists_weightInertia_of_coprime ab.le bg normal mul agree
    d.ap d.pg (CoprimeInertia.relIndex_coprime ab.le bk pp d.coprime)
  exact ⟨J, φ, d.descend i bk pj, CoprimeInertia.relIndex_lt ab bk i.upper.le,
    fun h => fail (d.of_inertia_normalizer i pj bk central minimal h)⟩

/-- Minimality within one ambient group and one prime. We retain the
inclusions of the nilpotent sections for divisibility arguments. -/
def SmallerSections (k : Type*) [Field k] (A K : Subgroup E) (p : ℕ) : Prop :=
  ∀ (D U L T : Subgroup E) (ψ : E → kˣ), A ≤ U → L ≤ K → CoprimeWeight D U L T ψ p →
    U.relIndex L < A.relIndex K → NoRegularCosets (D ⊓ normalizer (T : Set E)) U ψ

omit [Finite E] [IsAlgClosed k] in
/-- Choose a failed instance minimizing the order of the nilpotent quotient. -/
theorem exists_minimal_failure
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ (D U L T : Subgroup E) (ψ : E → kˣ), CoprimeWeight D U L T ψ p ∧ A ≤ U ∧ L ≤ K ∧
      ¬ NoRegularCosets (D ⊓ normalizer (T : Set E)) U ψ ∧ U < L ∧
      SmallerSections k U L p := by
  classical
  let Bad (n : ℕ) := ∃ (D U L T : Subgroup E) (ψ : E → kˣ), U.relIndex L = n ∧
    CoprimeWeight D U L T ψ p ∧ A ≤ U ∧ L ≤ K ∧ ¬ NoRegularCosets (D ⊓ normalizer (T : Set E)) U ψ
  have ex : ∃ n, Bad n := ⟨_, G, A, K, P, χ, rfl, d, le_rfl, le_rfl, fail⟩
  obtain ⟨D, U, L, T, ψ, size, e, au, lk, no⟩ := Nat.find_spec ex
  have lt : U < L := lt_of_le_not_ge e.ak (by
    intro le
    have t : D ≤ normalizer (T : Set E) := by
      have eq := sup_of_le_right (le.trans e.ap)
      simpa only [eq] using e.product
    exact no (by rw [inf_of_le_left t]; exact e.ramified))
  refine ⟨D, U, L, T, ψ, e, au, lk, no, lt, ?_⟩
  intro F V M Q ξ uv ml small smaller
  by_contra bad
  exact Nat.find_min ex (smaller.trans_eq size)
    ⟨_, _, _, _, _, rfl, small, au.trans uv, ml.trans lk, bad⟩

/-- After scalar descent only the nondegenerate alternating pairing
case can remain. The quantifier ranges over *every* central chief
section in the resulting group. -/
theorem exists_fully_ramified_failure
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ (D U L T : Subgroup E) (ψ : E → kˣ), CoprimeWeight D U L T ψ p ∧ A ≤ U ∧ L ≤ K ∧
      ¬ NoRegularCosets (D ⊓ normalizer (T : Set E)) U ψ ∧ U < L ∧
      ∀ B : Subgroup E, U < B → B ≤ L → D ≤ normalizer (B : Set E) → ⁅L,B⁆ ≤ U →
        (∀ C : Subgroup E, D ≤ normalizer (C : Set E) → U < C → C ≤ B → B ≤ C) →
        NoRegularCosets B U ψ := by
  obtain ⟨D, U, L, T, ψ, e, au, lk, no, lt, min⟩ := d.exists_minimal_failure fail
  refine ⟨D, U, L, T, ψ, e, au, lk, no, lt, ?_⟩
  intro B ab bk normal central minimal
  rcases e.weight.pairing_dichotomy ab.le (bk.trans e.kg) normal
    ((commutator_mono_left bk).trans central) minimal with sym | full
  · obtain ⟨J, φ, small, smaller, bad⟩ := e.scalar_descent ab bk normal central minimal sym no
    exact (bad (min _ _ _ _ _ ab.le inf_le_left small smaller)).elim
  · exact full

end CoprimeWeight
end CatLib.ProjectiveRep