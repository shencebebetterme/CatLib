/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:43 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.PairingRadical
public import CatLib.GroupTheory.SolvableRadical

/-! # Minimal normal subgroups and solvable inertia groups

If the commutator pairing between A and its centralizer separates the
elements of A, it supplies |A| distinct linear characters of the
centralizer. A subgroup on which all these characters vanish therefore
has relative index at least |A|.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup

variable {k G : Type*} [Field k] [Group G] [Finite G]

/-- Dedekind independence bounds a family of distinct characters that
are trivial on a common subgroup. That subgroup need not be normal. -/
theorem card_le_index_of_characters {ι : Type*} [Finite ι] (χ : ι → G →* kˣ)
    (inj : Function.Injective χ) (U : Subgroup G) (triv : ∀ i, U ≤ (χ i).ker) :
    Nat.card ι ≤ U.index := by
  let K : Subgroup G := ⨅ i, (χ i).ker
  have : K.Normal := normal_iInf_normal (a := fun i => (χ i).ker) fun _ => inferInstance
  have le : U ≤ K := le_iInf triv
  let f (i : ι) : G ⧸ K →* k := (Units.coeHom k).comp
    (QuotientGroup.lift K (χ i) (iInf_le (fun i => (χ i).ker) i))
  have one : Function.Injective f := by
    intro i j e
    apply inj
    ext x
    exact DFunLike.congr_fun e (QuotientGroup.mk' K x)
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (G ⧸ K)
  have bd : Nat.card ι ≤ Nat.card (G ⧸ K) := by
    simpa using ((linearIndependent_monoidHom (G ⧸ K) k).comp f one).fintype_card_le_finrank
  exact bd.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero U.index_ne_zero_of_finite) (index_dvd_of_le le))

variable {ψ : G → G → kˣ} (X : ProjectiveRep ψ) [Nontrivial X.V]
include X

/-- In a nonsolvable ambient group with solvable centralizer and
solvable subgroup J of index at most |A|, symmetry on C ∩ J already
forces symmetry on all of C. -/
theorem symmetric_centralizer (A : Subgroup G) [A.Normal]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (J : Subgroup G) [Group.IsSolvable J] (ns : ¬ Group.IsSolvable G)
    (bd : J.index ≤ Nat.card A) (cs : Group.IsSolvable (centralizer (A : Set G)))
    (sym : ∀ z : G, z ∈ centralizer (A : Set G) → z ∈ J → ∀ a : A, ψ z a = ψ a z) :
    ∀ z : G, z ∈ centralizer (A : Set G) → ∀ a : A, ψ z a = ψ a z := by
  let C := centralizer (A : Set G)
  have comm : A ≤ centralizer (C : Set G) := le_centralizer_iff.mpr le_rfl
  rcases X.pairing_with_minimal A C minimal comm with h | sep
  · exact fun z hz => h ⟨z,hz⟩
  let χ (i : A) := X.commutatorCharacter C i
    (fun z => (mem_centralizer_iff.mp z.2 _ i.2).symm)
  have inj : Function.Injective χ := by
    intro i j e
    by_contra ne
    obtain ⟨z, nz⟩ := sep i j ne
    exact nz (DFunLike.congr_fun e z)
  have low : Nat.card A ≤ J.relIndex C := by
    apply card_le_index_of_characters χ inj (J.subgroupOf C)
    intro i z hz
    exact div_eq_one.mpr (sym z z.2 hz i)
  -- The orbit of C on the cosets of J has size at least the full
  -- index. Hence J and C generate G, which contradicts solvability.
  have rel : J.relIndex C ≤ J.relIndex (J ⊔ C) :=
    relIndex_le_of_le_right le_sup_right index_ne_zero_of_finite
  have full : J ⊔ C = ⊤ := by
    by_contra proper
    have pos : 0 < J.relIndex (J ⊔ C) := Nat.pos_of_ne_zero index_ne_zero_of_finite
    have strict := Nat.mul_lt_mul_of_pos_left (one_lt_index_of_ne_top proper) pos
    rw [mul_one, relIndex_mul_index le_sup_left] at strict
    exact strict.not_ge (bd.trans (low.trans rel))
  have sol := solvable_sup J C
  rw [full] at sol
  exact (ns (Group.isSolvable_of_surjective
    (f := (Subgroup.topEquiv : _ ≃* G).toMonoidHom) Subgroup.topEquiv.surjective)).elim

end CatLib.ProjectiveRep
