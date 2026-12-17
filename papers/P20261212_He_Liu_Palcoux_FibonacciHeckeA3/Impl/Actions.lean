/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Algebra
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Words

/-! # Theorem 6.1, concrete actions and minimum internal ends

The ten examples are pairwise inequivalent under simultaneous permutation
of the three matrices. They satisfy the Fibonacci and type A₃ braid relations
and are connected. We compute the diagonal entries for every simple label at
every minimum, including the cases with several minima. Theorem
`Model.diagonal_iff_action` identifies a prescribed profile with its rooted
categorical action on simples. Distinct profiles give inequivalent actions.
The exhaustiveness proof for arbitrary module categories is in
`papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ActionClassification`.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions.Model

variable (r : Model)

theorem has_minimum : ∃ i, r.triple.height i = 0 := by cases r <;> decide +kernel

theorem minimum_iff (i : Fin r.rank) :
    (∀ j, r.triple.height i ≤ r.triple.height j) ↔ r.triple.height i = 0 := by
  obtain ⟨m, hm⟩ := r.has_minimum
  exact ⟨fun h => Nat.eq_zero_of_le_zero (hm ▸ h m), fun h _ => h ▸ Nat.zero_le _⟩

/-- The last column of Theorem 6.1. For every minimum vertex `i`, the coefficient
of the simple labeled by `word k` is the corresponding diagonal entry. -/
theorem minimum_diagonal (i : Fin r.rank)
    (h : ∀ j, r.triple.height i ≤ r.triple.height j) (k : Fin 24) :
    r.triple.product (word k) i i = r.profile k := by
  rw [Triple.product_apply]
  replace h := (r.minimum_iff i).mp h
  revert i
  cases r <;> revert k <;> decide +kernel

/-- The object `1 + [2132] + [12321]` of §9 occurs as the diagonal profile
at precisely the minimum of the rank-ten action in this catalog. -/
theorem rank_ten_iff (i : Fin r.rank) :
    (∀ k, r.triple.product (word k) i i = r10.profile k) ↔ r = r10 ∧ i.val = 0 := by
  simp only [Triple.product_apply]
  revert i
  cases r <;> decide +kernel

/-- Endpoint exchange on the ten labeled actions. -/
def flip : Model → Model
  | .r8 => .r8'
  | .r8' => .r8
  | .r16 => .r16'
  | .r16' => .r16
  | a => a

private def renumber : (s : Model) → Fin s.rank → Fin s.flip.rank
  | .r10 => (![0,3,2,1,7,5,6,4,8,9] : Fin 10 → Fin 10)
  | .r12 => (![0,1,2,3,5,4,7,6,8,9,10,11] : Fin 12 → Fin 12)
  | .r24 => (![0,3,2,1,8,5,7,6,4,13,14,11,12,9,10,19,17,16,18,15,22,21,20,23] : Fin 24 → Fin 24)
  | .r2 | .r4 | .r6 | .r8 | .r8' | .r16 | .r16' => id

private def Intertwines (s : Model) (c : Color) (i j : Fin s.rank) : Prop :=
  s.triple.exchange.N c i j = s.flip.triple.N c (s.renumber i) (s.renumber j)

private instance (s : Model) (c : Color) (i j : Fin s.rank) :
    Decidable (s.Intertwines c i j) := by unfold Intertwines; infer_instance

/-- Each endpoint swap is realized by a simultaneous permutation of basis labels. -/
theorem exchange_iso : r.triple.exchange.Isomorphic r.flip.triple := by
  have bij : Function.Bijective r.renumber := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_fin]
    unfold Function.Injective
    cases r <;> decide +kernel
  refine ⟨Equiv.ofBijective _ bij, ?_⟩
  change ∀ c i j, r.Intertwines c i j
  cases r <;> decide +kernel

/-- Exactly the two pairs at ranks eight and sixteen are exchanged. -/
theorem exchange_iff (s : Model) :
    r.triple.exchange.Isomorphic s.triple ↔ r.flip = s := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨f, hf⟩ := r.exchange_iso
    apply (r.flip.isomorphic_iff s).mp
    refine ⟨f.symm.trans e, fun c i j => ?_⟩
    simpa using (hf c (f.symm i) (f.symm j)).symm.trans (he c (f.symm i) (f.symm j))
  · rintro rfl
    exact r.exchange_iso

section Categorical

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (e : Fin 24 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, Module.finrank k
      ((e j).rep ⟶ (e v).rep ⊗ (e (generator c)).rep) = rank24.N c v j)

include unit sd fusion in
/-- The internal end of a simple has profile `r` precisely when the action
on simples can be numbered by the corresponding triple with that simple
at the root. This checks both directions for each prescribed profile. -/
theorem diagonal_iff_action {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [Fintype (SimpleClass M)]
    (ss : ∀ X : M, IsFiniteSemisimple X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (m : SimpleClass M) :
    (∀ i, Module.finrank k (m.rep ⟶ (e i).rep ⊙ₗ m.rep) = r.profile i) ↔
    ∃ f : Fin r.rank ≃ SimpleClass M, f r.root = m ∧ ∀ c i j,
      moduleActionMatrix k (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ) := by
  refine ⟨Model.action_of_diagonal k e unit sd fusion ss r irr m, ?_⟩
  rintro ⟨f, rfl, hf⟩ i
  have h := Model.product_of_action k e unit fusion ss r f hf i r.root r.root
  have low : ∀ j, r.triple.height r.root ≤ r.triple.height j :=
    (r.minimum_iff _).mpr (by cases r <;> rfl)
  rw [r.minimum_diagonal _ low] at h
  exact Nat.cast_injective (R := ℤ) h

include unit sd fusion in
/-- Categorifications of two distinct rows cannot be linearly equivalent
as modules with the three colors fixed. -/
theorem eq_of_module_equivalence (s : Model) (A B : Mon C)
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (ha : ∀ i, Module.finrank k ((e i).rep ⟶ A.X) = r.profile i)
    (hb : ∀ i, Module.finrank k ((e i).rep ⟶ B.X) = s.profile i)
    (E : ModuleEquivalence C (RightModules A.X) (RightModules B.X))
    [E.toFunctor.Additive] [E.toFunctor.Linear k] : r = s := by
  obtain ⟨f, hf⟩ := Model.action_of_algebra k e unit sd fusion r A sa ha
  obtain ⟨g, hg⟩ := Model.action_of_algebra k e unit sd fusion s B sb hb
  let d := SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence
  let p := (f.trans d).trans g.symm
  apply (r.isomorphic_iff s).mp
  refine ⟨p, ?_⟩
  intro c i j
  apply Nat.cast_injective (R := ℤ)
  rw [← hf, ← hg]
  simp only [p, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (ModuleEquivalence.moduleActionMatrix_map k E (e (generator c)).rep (f j) (f i)).symm

end Categorical

end CatLib.MoritaClassification.Actions.Model
